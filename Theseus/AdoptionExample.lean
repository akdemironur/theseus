import Theseus.AdoptionTrace
import Theseus.RollbackResults
import Lean.Elab.Tactic.Decide

/-! Witness the construction hypotheses on the shared hand-built program.
    The two destructor bodies differ only after the two adoptions. At each
    intervening step the kernel checks the input instruction, the transition
    and the blocks protected by the construction invariant. -/

namespace Theseus.RollbackExample

open RollbackTrace

def parent : Addr := ⟨2, 0⟩
def thrown : ExceptionObject := ⟨.int, .loc ⟨8, 0⟩⟩

private structure Point where
  code : Code
  vs : Stack
  mem : Memory

private def Point.state (x : Point) := State.live x.code x.vs x.mem

private def point (p : Program) (n : Nat) : Point :=
  match atStep p n with
  | .live k vs m => ⟨k, vs, m⟩
  | .final _ => ⟨[], [], default⟩

private def block (p : Program) (n j : Nat) : Block :=
  ((point p n).mem.blocks[j]?.join).getD default

def ownerAtStart (escape : Bool) := block (program escape) 12 parent.block
def atFailure (escape : Bool) := (point (program escape) 62).mem
def continuation (escape : Bool) := (point (program escape) 62).code.drop 3

private def firstField : Member := ⟨"first", false, some first.addr, 0⟩
private def lastField : Member := ⟨"last", false, some last.addr, 8⟩

private def At (p : Program) (mode : Policy) (later : List Member)
    (done : List Ticket) (n : Nat) : Prop :=
  let x := point p n
  Building p mode parent (block p 12 parent.block) (atStep p 12) later done x.code x.vs x.mem

private structure Checkpoint where
  transition : Option Transition
  ordinary : Bool
  preserved : List (Option (Option Block))

private def protectedBlocks (x : Point) (done : List Ticket) :=
  x.mem.blocks[parent.block]? :: done.map (fun t => x.mem.blocks[t.addr.block]?)

private def actual (p : Program) (done : List Ticket) (n : Nat) : Checkpoint :=
  let s := point p n
  let t := point p (n + 1)
  ⟨step p s.state, ordinaryConstruction s.code, protectedBlocks t done⟩

private def required (p : Program) (done : List Ticket) (n : Nat) : Checkpoint :=
  let s := point p n
  let t := point p (n + 1)
  let label := ((step p s.state).map Prod.fst).getD ""
  ⟨some (label, t.state), true, protectedBlocks s done⟩

private theorem advance {p : Program} {mode : Policy} {later : List Member}
    {done : List Ticket} {n : Nat} (count : Nat) (h : At p mode later done n)
    (checks : (List.range' n count).map (actual p done) =
              (List.range' n count).map (required p done)) :
    At p mode later done (n + count) := by
  induction count generalizing n with
  | zero => exact h
  | succ count ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons] at checks
    obtain ⟨now, rest⟩ := List.cons.inj checks
    obtain ⟨st, ordinary, frame⟩ := Checkpoint.mk.inj now
    obtain ⟨root, same⟩ := List.cons.inj frame
    rw [show n + (count + 1) = n + 1 + count by omega]
    exact ih (.quiet h (step_sound st) ordinary root (List.map_inj_left.mp same)) rest

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

/- As for `decide +kernel`, use kernel reduction for the large closed
   computations. The only candidate proof is reflexivity. In particular
   machine states and blocks need no decidable equality instance. -/
open Lean Meta Elab Tactic in
scoped elab "checkpoint_rfl" : tactic =>
  closeMainGoalUsing `checkpoint_rfl fun goal _ => do
    let some (_, _, rhs) := (← whnf goal).eq? | throwError "expected equality, got {goal}"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

private def Checkpoint.action (x : Checkpoint) := (x.transition, x.ordinary)

private theorem silentRange (p : Program) (mode : Policy) (n count : Nat)
    (checks : (List.range' n count).map (fun i => (actual p [] i).action) =
              (List.range' n count).map (fun i => (required p [] i).action)) :
    Walk p mode (point p n).state [] (point p (n + count)).state := by
  induction count generalizing n with
  | zero => exact .refl
  | succ count ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons] at checks
    obtain ⟨now, rest⟩ := List.cons.inj checks
    obtain ⟨st, ordinary⟩ := Prod.mk.inj now
    have silent : observe (point p n).state (point p (n + 1)).state = [] :=
      ordinaryConstruction_silent (code := (point p n).code) ordinary
    rw [show n + (count + 1) = n + 1 + count by omega]
    simpa only [silent, List.append_nil] using Walk.cons (step_sound st) (ih _ rest)

/-- Enter the constructor with both member slots reserved and no
    preceding adoption or destructor-entry observation. -/
theorem initial_walk (escape : Bool) (mode : Policy) :
    Walk (program escape) mode (initial (program escape)) [] (atStep (program escape) 12) := by
  have start : initial (program escape) = (point (program escape) 0).state := by checkpoint_rfl
  have finish : atStep (program escape) 12 = (point (program escape) (0 + 12)).state := by
    checkpoint_rfl
  rw [start, finish]
  exact silentRange _ _ 0 12 (by checkpoint_rfl)

private theorem beginOwner (escape : Bool) (mode : Policy) :
    At (program escape) mode [firstField, lastField] [] 12 := by
  have fields : (ownerAtStart escape).fields = [firstField, lastField] := by checkpoint_rfl
  rw [← fields]
  refine Building.beginOwner (owner := ownerAtStart escape) ?_ ?_ ?_ ?_ ?_
  · checkpoint_rfl
  · checkpoint_rfl
  · checkpoint_rfl
  · checkpoint_rfl
  rw [fields]
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine ⟨first.addr, block (program escape) 12 first.addr.block, "First",
      rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> checkpoint_rfl
  · refine ⟨last.addr, block (program escape) 12 last.addr.block, "Last",
      rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> checkpoint_rfl

private theorem beforeFirst (escape : Bool) (mode : Policy) :
    At (program escape) mode [firstField, lastField] [] 31 :=
  advance 19 (beginOwner escape mode) (by checkpoint_rfl)

private theorem adopt {p : Program} {mode : Policy} {later : List Member}
    {done : List Ticket} {n : Nat} {f : Member}
    (h : At p mode (f :: later) done n) (t : Ticket) (name : String)
    (code : (point p n).code =
      .initField ⟨.record name, .prvalue, "nested rollback"⟩ none ⟨f.id, .record name, false⟩ ::
        (point p (n+1)).code)
    (stack : (point p n).vs = .loc t.addr :: (point p (n+1)).vs)
    (selected : (block p 12 parent.block).fields.find? (·.id == f.id) = some f)
    (lt : parent.block < t.addr.block) (ix : t.addr.index = 0)
    (present : (point p n).mem.blocks[t.addr.block]? = some (some (block p n t.addr.block)))
    (member : (block p n t.addr.block).storage = .member)
    (owed : (block p n t.addr.block).owedAt = none)
    (single : (block p n t.addr.block).elements = none)
    (root : (block p n t.addr.block).derivedRoot = none)
    (refs : (block p n t.addr.block).fields.all Member.isRef = true)
    (site : fieldOwner (point p n).mem none = .ok (.loc parent))
    (init : (point p n).mem.initField (.loc parent) ⟨f.id, .record name, false⟩ (.loc t.addr) =
      .ok (point p (n+1)).mem)
    (ticket : ticketAt (point p (n+1)).mem t.addr = t)
    (named : t.dtor.isEmpty = false) :
    At p mode later (done ++ [t]) (n+1) := by
  unfold At at h ⊢
  dsimp only at h ⊢
  rw [code, stack] at h
  have transfer := Building.adopt h (name := name) rfl rfl selected lt ix present
    ⟨member, owed, single, root, List.all_eq_true.mp refs⟩ site init (ticket.symm ▸ named)
  rw [ticket] at transfer
  exact transfer

private theorem afterFirst (escape : Bool) (mode : Policy) :
    At (program escape) mode [lastField] [first] 32 := by
  refine adopt (beforeFirst escape mode) first "First" ?_ ?_ ?_ (by decide) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> checkpoint_rfl

private theorem beforeLast (escape : Bool) (mode : Policy) :
    At (program escape) mode [lastField] [first] 50 :=
  advance 18 (afterFirst escape mode) (by checkpoint_rfl)

private theorem afterLast (escape : Bool) (mode : Policy) :
    At (program escape) mode [] [first, last] 51 := by
  refine adopt (beforeLast escape mode) last "Last" ?_ ?_ ?_ (by decide) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> checkpoint_rfl

private theorem beforeGuard (escape : Bool) (mode : Policy) :
    At (program escape) mode [] [first, last] 62 :=
  advance 11 (afterLast escape mode) (by checkpoint_rfl)

def guardCode (escape : Bool) : Code :=
  .drop :: .register "~Owner" (.loc parent) :: continuation escape

theorem guard_present (escape : Bool) :
    FailureGuard parent (guardCode escape) (continuation escape) :=
  .drop .register

theorem failed (escape : Bool) :
    atStep (program escape) 62 =
      .live (.propagate thrown :: guardCode escape) [] (atFailure escape) := by
  checkpoint_rfl

/-- Both successful transfers occur before the failed owner's guard.
    The still-unstarted suffix is empty in this instance. -/
theorem constructed (escape : Bool) (mode : Policy) :
    Building (program escape) mode parent (ownerAtStart escape)
      (atStep (program escape) 12) [] [first, last]
      (.propagate thrown :: guardCode escape) [] (atFailure escape) := by
  have h := beforeGuard escape mode
  unfold At at h
  dsimp only at h
  have code : (point (program escape) 62).code = .propagate thrown :: guardCode escape := by
    checkpoint_rfl
  have stack : (point (program escape) 62).vs = [] := by checkpoint_rfl
  rw [code, stack] at h
  exact h

/-- Identify the checkpoint for subsequent user destructor execution. -/
theorem scheduled (escape : Bool) :
    atStep (program escape) 64 =
      .live ([last.instr, first.instr, .endObject (.loc parent), .propagate thrown] ++
        continuation escape) [] (atFailure escape) := by
  checkpoint_rfl

/-- Instantiate the construction theorem and relate its conclusion to
    both the reachable entry and the executable rollback checkpoint. -/
theorem construction (escape : Bool) (mode : Policy) :
    Reaches (program escape) mode (initial (program escape)) (atStep (program escape) 12) ∧
    Walk (program escape) mode (atStep (program escape) 12) [.adopted first, .adopted last]
      (atStep (program escape) 64) ∧
    Ready (atFailure escape) [last, first] ∧
    ([last, first].map (fun t => t.addr.block)).Nodup ∧
    ∀ t ∈ [last, first], LeafAt (atFailure escape) t := by
  have built := constructed escape mode
  obtain ⟨walk, live, distinct⟩ := built.rollback (guard_present escape) (by simp)
  rw [scheduled]
  exact ⟨atStep_reachable _ _, walk, live, distinct, built.leaves⟩

end Theseus.RollbackExample
