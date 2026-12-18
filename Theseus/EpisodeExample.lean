import Theseus.RollbackCut
import Theseus.AdoptionExample

/-! Concrete executions of the two leaf destructors in the rollback
example. The bodies share a scalar and run through the machine's actual
call, return, barrier, assignment and exception instructions. -/

namespace Theseus.RollbackExample
open RollbackTrace

/-- Protect the constructing owner and both leaf lifetimes. -/
def held (j : Nat) : Prop := j = 2 ∨ j = 3 ∨ j = 4

private structure Cursor where
  cmd : Instr
  tail : Code
  vs : Stack
  mem : Memory

private def Cursor.code (c : Cursor) := c.cmd :: c.tail
private def Cursor.state (c : Cursor) := State.live c.code c.vs c.mem

private def cursor (p : Program) (n : Nat) : Cursor :=
  match atStep p n with
  | .live (cmd :: k) vs m => ⟨cmd, k, vs, m⟩
  | _ => ⟨.drop, [], [], default⟩

/-- The modeled writes to n are at steps 78 and 101. Steps 84 and
107 expire the corresponding receiver bindings. All other ordinary
steps in these bodies leave the block array alone. -/
private def editIndex : Nat → Option Nat
  | 78 | 101 => some 1
  | 84 => some 9
  | 107 => some 10
  | _ => none

private def edited (n : Nat) (m out : Memory) : Memory :=
  let bs := match editIndex n with
    | some j => m.blocks.setIfInBounds j out.blocks[j]?.join
    | none => m.blocks
  ⟨bs, out.scopes⟩

private theorem edited_ok (n : Nat) (m out : Memory) : Edit held m (edited n m out) := by
  unfold edited
  split
  · rename_i j hj
    have away : ¬held j := by
      unfold editIndex at hj
      split at hj <;> cases hj <;> simp [held]
    exact .trans (.write away) .scopes
  · exact .scopes

private structure Check where
  plain : Bool
  transition : Option Transition
  store : Memory

private def fromMachine (p : Program) (n : Nat) : Check :=
  let c := cursor p n
  ⟨plain c.cmd, step p c.state, (cursor p (n+1)).mem⟩

private def required (p : Program) (n : Nat) : Check :=
  let c := cursor p n
  let after := cursor p (n+1)
  let label := ((step p c.state).map Prod.fst).getD ""
  ⟨true, some (label, after.state), edited (n+1) c.mem after.mem⟩

private def Segment (p : Program) (mode : Policy) (i j : Nat) : Prop :=
  let x := cursor p i
  let y := cursor p j
  Body p mode held x.code x.vs x.mem y.code y.vs y.mem

private theorem segment {p : Program} {mode : Policy} {i : Nat} (count : Nat)
    (h : (List.range' i count).map (fromMachine p) =
         (List.range' i count).map (required p)) :
    Segment p mode i (i + count) := by
  induction count generalizing i with
  | zero => exact Body.refl
  | succ count ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons] at h
    obtain ⟨now, rest⟩ := List.cons.inj h
    obtain ⟨ordinary, st, store⟩ := Check.mk.inj now
    have edit := edited_ok (i+1) (cursor p i).mem (cursor p (i+1)).mem
    rw [← store] at edit
    rw [show i + (count + 1) = i + 1 + count by omega]
    exact .step ordinary (step_sound st) edit (ih rest)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

private theorem lastBody (mode : Policy) : Segment (program false) mode 65 85 :=
  segment (i := 65) 20 (by checkpoint_rfl)

private theorem firstBody (mode : Policy) : Segment (program false) mode 88 109 :=
  segment (i := 88) 21 (by checkpoint_rfl)

private theorem escapingBody (mode : Policy) : Segment (program true) mode 65 82 :=
  segment (i := 65) 17 (by checkpoint_rfl)

private def during (m : Memory) (a : Addr) : Memory :=
  (m.beginDestruction (.loc a)).toOption.getD default

/-- The launch creates a fresh receiver cell and changes scopes. The
transition and the call setup are checked separately. -/
private theorem launch {p : Program} {mode : Policy} {k : Code} {m : Memory}
    (t : Ticket) (x : Cursor)
    (h : step p (.live (t.instr :: k) [] m) = some ("destroy", x.state))
    (beginStep : m.beginDestruction (.loc t.addr) = .ok (during m t.addr))
    (extra : x.mem.blocks = (during m t.addr).blocks.push
      x.mem.blocks[(during m t.addr).blocks.size]?.join) :
    Call p mode held t.dtor t.addr k [] m x.code x.vs x.mem := by
  refine ⟨step_sound h, _, beginStep, ?_⟩
  have setup : x.mem = ⟨(during m t.addr).blocks.push
      x.mem.blocks[(during m t.addr).blocks.size]?.join, x.mem.scopes⟩ :=
    congrArg (fun bs => Memory.mk bs x.mem.scopes) extra
  rw [setup]
  exact .trans .append .scopes

private theorem returns {p : Program} {mode : Policy} {tail k : Code}
    {m : Memory} {out : Option Memory} {i j : Nat}
    (t : Ticket) (barrier : Bool) (body : Segment p mode i j)
    (call : Call p mode held t.dtor t.addr k [] m
      (cursor p i).code (cursor p i).vs (cursor p i).mem)
    (exit : (cursor p j).code = .destroyMembers (.loc t.addr) :: gated barrier k)
    (stack : (cursor p j).vs = [])
    (next : Episode p mode held parent thrown tail k []
      ((cursor p j).mem.finishDestruction (.loc t.addr)) out) :
    Episode p mode held parent thrown tail (t.instr :: k) [] m out := by
  refine .next (barrier := barrier) call ?_ next
  unfold Segment at body
  dsimp only at body
  rw [exit, stack] at body
  exact body

def afterEpisode (escape : Bool) : Option Memory :=
  if escape then none else some (cursor (program false) 113).mem

private def cleanup (escape : Bool) : Code :=
  [last.instr, first.instr, .endObject (.loc parent), .propagate thrown] ++ continuation escape

/-- Stop just after Last changes n. This witness needs no reasoning
about a future return, throw or retirement. -/
theorem paused (escape : Bool) (mode : Policy) :
    ∃ c us out, atStep (program escape) 78 = .live c us out ∧
      Interrupted (program escape) mode held 1
        ([last.instr, first.instr, .endObject (.loc parent), .propagate thrown] ++
          continuation escape) [] (atFailure escape) c us out := by
  have fragment : Segment (program escape) mode 65 78 :=
    segment (i := 65) 13 (by cases escape <;> checkpoint_rfl)
  let t := cursor (program escape) 78
  refine ⟨t.code, t.vs, t.mem, ?_, .active
    (launch last (cursor (program escape) 65) ?_ ?_ ?_) fragment⟩
  · unfold t; cases escape <;> checkpoint_rfl
  all_goals cases escape <;> checkpoint_rfl

private theorem normalEpisode (mode : Policy) :
    Episode (program false) mode held parent thrown (continuation false)
      (cleanup false) [] (atFailure false) (afterEpisode false) := by
  refine returns last false (lastBody mode)
    (launch last (cursor (program false) 65) ?_ ?_ ?_) ?_ ?_ ?_
  all_goals try checkpoint_rfl
  refine returns first true (firstBody mode)
    (launch first (cursor (program false) 88) ?_ ?_ ?_) ?_ ?_ ?_
  all_goals try checkpoint_rfl
  let m := (cursor (program false) 109).mem.finishDestruction (.loc first.addr)
  have done : afterEpisode false = some (m.finishDestruction (.loc parent)) := by
    unfold m
    checkpoint_rfl
  rw [done]
  exact .finish

private theorem escapingEpisode (mode : Policy) :
    Episode (program true) mode held parent thrown (continuation true)
      (cleanup true) [] (atFailure true) none := by
  let x := cursor (program true) 82
  let ex : ExceptionObject := ⟨.int, .loc ⟨10, 0⟩⟩
  let i : Info := ⟨.void, .prvalue, "nested rollback"⟩
  let out := ((x.mem.newException .int (.num 2)).toOption.map Prod.fst).getD default
  have body := escapingBody mode
  unfold Segment at body
  dsimp only at body
  have ending : (cursor (program true) 82).code = .throwValue i .int :: x.tail := by
    unfold x i
    checkpoint_rfl
  rw [ending] at body
  refine Episode.escape (ex := ex) (rest := []) (raised := out)
    (launch last (cursor (program true) 65) ?_ ?_ ?_) body
    (throwValue_iff.mpr ?_) (escapesCleanup_iff.mpr ?_)
  all_goals try dsimp only [out, x, i, ex]
  all_goals checkpoint_rfl

/-- The normal path returns from both real bodies and releases the
owner. The exceptional path reaches the second throw in Last. -/
theorem episode (escape : Bool) (mode : Policy) :
    Episode (program escape) mode held parent thrown (continuation escape)
      ([last.instr, first.instr, .endObject (.loc parent), .propagate thrown] ++
        continuation escape) [] (atFailure escape) (afterEpisode escape) := by
  cases escape
  · exact normalEpisode mode
  · exact escapingEpisode mode


theorem episode_endpoint (escape : Bool) :
    endpoint thrown (continuation escape) [] (afterEpisode escape) =
      atStep (program escape) (if escape then 83 else 113) := by
  cases escape <;> checkpoint_rfl

/-- Read the named local only at its original address, while still live. -/
def counterAt : State → Option Value
  | .live _ _ m =>
    match m.lookup "n" with
    | .ok (.loc ⟨1, 0⟩) => (m.load (.loc ⟨1, 0⟩)).toOption
    | _ => none
  | .final _ => none

def WritesAt (p : Program) (mode : Policy) (index : Nat) (before after : Int) : Prop :=
  Step p mode (atStep p index) (atStep p (index + 1)) ∧
    counterAt (atStep p index) = some (.num before) ∧
    counterAt (atStep p (index + 1)) = some (.num after)

/-- Last stores 40 before either path diverges. On escape it stays 40
up to the throw. On normal return First reads that value and writes 42,
which survives the release of the owner. -/
theorem body_writes (escape : Bool) (mode : Policy) :
    WritesAt (program escape) mode 77 0 40 ∧
    if escape then counterAt (atStep (program escape) 82) = some (.num 40)
    else WritesAt (program escape) mode 100 40 42 ∧
      counterAt (atStep (program escape) 113) = some (.num 42) := by
  constructor
  · refine ⟨step_sound (label := "applyBinary") ?_, ?_, ?_⟩
    all_goals cases escape <;> checkpoint_rfl
  · cases escape
    · change WritesAt (program false) mode 100 40 42 ∧ _
      refine ⟨⟨step_sound (label := "applyBinary") ?_, ?_, ?_⟩, ?_⟩ <;> checkpoint_rfl
    · change counterAt (atStep (program true) 82) = some (.num 40)
      checkpoint_rfl

end Theseus.RollbackExample
