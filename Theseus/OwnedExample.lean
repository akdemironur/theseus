import Theseus.OwnedFrame
import Theseus.CoreStraight
import Theseus.LedgerProof
import Theseus.AdoptionExample
open Theseus.RollbackExample

/-! Two same-typed fields on each of two distinct roots. The later
constructor throws *after* both adoptions. Each leaf throws locally
and catches its own exception even when the first exception is suspended.
The outer handler can observe an arbitrary list of surviving field values. -/
namespace Theseus.OwnedExample
open CoreLife Ledger

private def num (n : Int) : Expr := .lit ⟨.int,.prvalue,""⟩ n
private def throwInt (n : Int) : Stmt := .eval (.raise ⟨.void,.prvalue,""⟩ (some (num n)))
private def leaf : Ty := .record "Leaf"
private def pair : Ty := .record "Pair"
private def tag : Param := ⟨"tag",.int,false⟩
private def left : Param := ⟨"left",leaf,false⟩
private def right : Param := ⟨"right",leaf,false⟩
private def first : Param := ⟨"first",pair,false⟩
private def later : Param := ⟨"later",pair,false⟩
private def initLeaf (n : Int) : Expr :=
  .construct ⟨leaf,.prvalue,""⟩ "{}makeLeaf" [num n]

private def constructors : List Func :=
  [{name := "makeLeaf", params := [receiver "Leaf",⟨"n",.int,false⟩], result := .void
    body := .seq [.fieldInit tag (.cast ⟨.int,.prvalue,""⟩ "LValueToRValue"
      (.var ⟨.int,.lvalue,""⟩ "n"))]},
   {name := "dropLeaf", params := [receiver "Leaf"], result := .void
    nonThrowing := true
    body := .attempt (.block [throwInt 8]) [(none,.block [])]},
   {name := "makePair", params := [receiver "Pair"], result := .void
    body := .seq [.fieldInit left (initLeaf 1),.fieldInit right (initLeaf 2)]},
   {name := "failPair", params := [receiver "Pair",⟨"extra",.int,false⟩], result := .void
    body := .seq [.fieldInit left (initLeaf 3),.fieldInit right (initLeaf 4),throwInt 7]},
   {name := "dropPair", params := [receiver "Pair"], result := .void
    nonThrowing := true, body := .block []}]

def select (side : Bool) : Expr :=
  let pairObj := Expr.var ⟨pair,.lvalue,""⟩ first.id
  let leafObj := Expr.member ⟨leaf,.lvalue,""⟩ pairObj (if side then left.id else right.id)
  .cast ⟨.int,.prvalue,""⟩ "LValueToRValue" (.member ⟨.int,.lvalue,""⟩ leafObj tag.id)

def read (side : Bool) : Stmt := .eval (select side)

private def outer : Stmt := .decl first (.construct ⟨pair,.prvalue,""⟩ "{}makePair" [])
private def inner : Stmt := .decl later (.construct ⟨pair,.prvalue,""⟩ "{}failPair" [num 0])
private def finish : Stmt := .ret (some (select true))
private def body (xs : List Bool) : Stmt :=
  .block [outer,.attempt (.block [inner]) [(none,.block (xs.map read))],finish]

def program (xs : List Bool) : Program :=
  { funcs := {name := "main",params := [],result := .int,body := body xs} :: constructors
    records := [{name := "Leaf",fields := [tag],dtor := some "dropLeaf"},
      {name := "Pair",fields := [left,right],dtor := some "dropPair"}] }

/-- The charts and execution use the same endpoints. We retain replay
only to relate entry words to the postcondition of each chart. -/
def Connect (p : Program) (x y : Point) : Prop :=
  ∃ w, Straight p x w y ∧ replay x.book w = some y.book

private theorem Connect.refl {p x} : Connect p x x := ⟨[],Straight.refl,rfl⟩

private theorem Connect.trans {p x y z} (a : Connect p x y) (b : Connect p y z) :
    Connect p x z := by
  obtain ⟨_,u,book⟩ := a
  obtain ⟨_,v,next⟩ := b
  exact ⟨_,u.trans v,by rw [replay_append,book]; exact next⟩

/-- Group straight instructions to amortize kernel conversion. A group
can be used only when every single outgoing list is a singleton and every
local check succeeds. The single-instruction rule is always available. -/
private structure Bundle (p : Program) where
  run : Point → Option Point
  sound : ∀ {x y}, run x = some y → Connect p x y

private def single (p : Program) : Bundle p where
  run := fun x => do
    let [t] := outgoing p x.state | none
    guard (x.ok checks)
    x.next checks t
  sound := by
    intro x y ok
    split at ok
    · rename_i t hout
      simp only [guard] at ok
      split at ok
      · have nxt : x.next checks t = some y := ok
        have eq := (next_iff.mp nxt).2.2
        have live : ∃ k vs m, x.state = .live k vs m := by
          cases hs : x.state with
          | live => exact ⟨_,_,_,rfl⟩
          | final =>
            have st : Step p .all x.state t := mem_outgoing.mp (by rw [hout]; exact .head _)
            rw [hs] at st
            cases st
        exact ⟨_,Straight.step (p:=p) (x:=x) (y:=y) live (by assumption)
          (by rw [hout,eq]) (by rw [eq]; exact nxt),by rw [eq]; exact (next_iff.mp nxt).2.1⟩
      · contradiction
    · contradiction

/-- Keep the join at the outer try explicit so we can state the frame
spanning just the failure and rollback. -/
private def piece (p : Program) : Bundle p where
  run x := match x.state with
    | .live (.exec (.attempt ..) :: .exec (.ret ..) :: _) _ _ => none
    | _ => (single p).run x
  sound := by
    intro x y ok
    split at ok
    · contradiction
    · exact (single p).sound ok

private def twice (b : ∀ p, Bundle p) (p : Program) : Bundle p where
  run x := ((b p).run x).bind (b p).run
  sound := by
    intro x y ok
    obtain ⟨_,a,c⟩ := Option.bind_eq_some_iff.mp ok
    exact ((b p).sound a).trans ((b p).sound c)

private theorem advance {p : Program} {x y : Point} (b : ∀ p, Bundle p)
    (defined : ((b p).run x).isSome = true)
    (rest : Connect p (((b p).run x).getD x) y) : Connect p x y := by
  have ok : (b p).run x = some (((b p).run x).getD x) := by
    cases eq : (b p).run x <;> simp_all
  exact ((b p).sound ok).trans rest

open Lean Meta Elab Tactic in
local elab "local_eq" : tactic =>
  closeMainGoalUsing `local_eq fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_,_,rhs) := goal.eq? | throwError "expected equality"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

set_option maxHeartbeats 40000000
set_option maxRecDepth 10000

def rootId := (default : Memory).blocks.size
private def pairBlock : Block :=
  {storage := .auto, localDecl := some first.id, size := 1, fill := .uninit, cells := ∅,
   ty := some pair, recordBytes := 8
   fields := [⟨left.id,false,some ⟨rootId+1,0⟩,0⟩,⟨right.id,false,some ⟨rootId+2,0⟩,4⟩]}
private def leafBlock (j off : Nat) : Block :=
  {storage := .member, size := 1, fill := .uninit, cells := ∅, position := some (rootId,off)
   ty := some leaf, recordBytes := 4, destructor := some "dropLeaf"
   fields := [⟨tag.id,false,some ⟨j,0⟩,0⟩]}
private def numberBlock (storage : Storage) (pos : Option (Nat × Nat)) (n : Int) : Block :=
  {storage,size := 1,fill := .uninit,cells := Std.TreeMap.ofList [(0,Value.num n)],
    ty := some .int, position := pos}

def built : Memory :=
  ⟨#[none,some pairBlock,some (leafBlock (rootId+4) 0),some (leafBlock (rootId+7) 4),
     none,some (numberBlock .member (some (rootId+1,0)) 1),
     none,none,some (numberBlock .member (some (rootId+2,0)) 2),none,none],
    [{names := [(first.id,⟨rootId,0⟩)],owned := [rootId],
      exits := [("dropPair",.loc ⟨rootId,0⟩)]},{}]⟩

def failedId := built.blocks.size
private def thrownId := failedId + (built.blocks.size - 1) + 1
def recovered : Memory :=
  ⟨built.blocks ++ Array.replicate (thrownId - failedId) none ++
    #[some (numberBlock .exception none 7),none,none,none,none], {} :: {} :: built.scopes⟩

private def firstBook : Book :=
  {roots := [⟨⟨⟨rootId,0⟩,0,"dropPair"⟩,.live,
    [⟨⟨rootId+2,0⟩,0,"dropLeaf"⟩,⟨⟨rootId+1,0⟩,0,"dropLeaf"⟩]⟩]}

private def atHandler (xs : List Bool) : Point :=
  ⟨.live ((xs.map read).map Instr.exec ++ [.leave,.leave,.endCatch ⟨.int,.loc ⟨thrownId,0⟩⟩,
    .exec finish,.leave,.endCall "main" .int]) [] recovered,
    {firstBook with entered := [(⟨failedId+1,0⟩,0),(⟨failedId+2,0⟩,0)]}⟩

private def beforeTry (xs : List Bool) : Point :=
  ⟨.live [.exec (.attempt (.block [inner]) [(none,.block (xs.map read))]),
     .exec finish,.leave,.endCall "main" .int] [] built,firstBook⟩

private theorem arrive {p : Program} {x y : Point} (eq : x = y) : Connect p x y := by
  cases eq; exact Connect.refl

local macro "follow" : tactic =>
  `(tactic| repeat first
    | (refine arrive ?_; local_eq)
    | (refine advance (twice (twice (twice (twice piece)))) ?_ ?_; local_eq)
    | (refine advance (twice (twice piece)) ?_ ?_; local_eq)
    | (refine advance single ?_ ?_; local_eq))

theorem buildFirst (xs : List Bool) :
    Connect (program xs) (start (program xs)) (beforeTry xs) := by follow

theorem rollback (xs : List Bool) :
    Connect (program xs) (beforeTry xs) (atHandler xs) := by follow

private theorem stepRead (xs ys : List Bool) (side : Bool) :
    Connect (program xs) (atHandler (side :: ys)) (atHandler ys) := by
  cases side <;> follow

private def done : Point :=
  ⟨.final (.normal 1), {entered := [(⟨rootId+1,0⟩,0),(⟨rootId+2,0⟩,0),(⟨rootId,0⟩,0),
    (⟨failedId+1,0⟩,0),(⟨failedId+2,0⟩,0)]}⟩

theorem returnFirst (xs : List Bool) :
    Connect (program xs) (atHandler []) done := by follow

private theorem flow_reads (xs ys : List Bool) :
    sequenceFlow (program xs) [first] none (ys.map read) = some none := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    cases b <;> exact ih

theorem screened (xs : List Bool) : screen (program xs) = true := by
  have handler : flow (program xs) [first] none
      (.attempt (.block [inner]) [(none,.block (xs.map read))]) = some none := by
    change (do
      let b ← sequenceFlow (program xs) [first] none (xs.map read)
      guard ((none : Gap) == b || false)
      return b) = some none
    rw [flow_reads]
    rfl
  have main : flow (program xs) [] none (body xs) = some none := by
    change (do
      let b ← flow (program xs) [first] none
        (.attempt (.block [inner]) [(none,.block (xs.map read))])
      sequenceFlow (program xs) [first] b [finish]) = some none
    rw [handler]
    rfl
  have eq : screen (program xs) = ((flow (program xs) [] none (body xs) == some none) && true) := by checkpoint_rfl
  rw [eq,main]
  rfl

/-- The earlier owner, every nested slot and its original registration
have survived the later scope and all actions of its rollback. -/
theorem unaffected : Owned.Preserved built recovered rootId := by
  constructor
  intro j b _ present
  have lim := (Array.getElem?_eq_some_iff.mp present).choose
  constructor
  · change ((built.blocks ++ _) ++ _)[j]? = some (some b)
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left lim, present]
  · change Owned.entries {built with scopes := {} :: {} :: built.scopes} j =
      Owned.entries built j
    simp [Owned.entries]

theorem live_pair : Owned.Root built rootId ∧ Owned.Root recovered rootId ∧
    recovered.scheduled ⟨rootId,0⟩ "dropPair" = true := by
  have root : Owned.Root built rootId := ⟨pairBlock,rfl,⟨"Pair",rfl⟩,rfl⟩
  exact ⟨root,(unaffected.owner ⟨root,.self⟩).1,by checkpoint_rfl⟩

theorem handler (xs ys : List Bool) :
    Connect (program xs) (atHandler ys) (atHandler []) := by
  induction ys with
  | nil => exact Connect.refl
  | cons y ys ih => exact (stepRead xs ys y).trans ih

private theorem complete (xs : List Bool) :
    Connect (program xs) (start (program xs)) done :=
  (((buildFirst xs).trans (rollback xs)).trans (handler xs xs)).trans (returnFirst xs)

theorem accepted (xs : List Bool) : Accepted (program xs) := by
  obtain ⟨_,s,_⟩ := complete xs
  exact ⟨screened xs,s.closed (by checkpoint_rfl) (o := .normal 1) rfl⟩

/-- Right, left for the failed root, followed by the earlier complete
root and then its right and left children. No entry for the failed root. -/
def entries : List (Addr × Nat) :=
  [(⟨failedId+2,0⟩,0),(⟨failedId+1,0⟩,0),(⟨rootId,0⟩,0),(⟨rootId+2,0⟩,0),(⟨rootId+1,0⟩,0)]

theorem exact (xs : List Bool) :
    ∃ word, word.filterMap Event.entry = entries ∧
      ∀ w o, Walk (program xs) .all (initial (program xs)) w (.final o) ↔
        w = word ∧ o = .normal 1 := by
  obtain ⟨word,s,book⟩ := complete xs
  have eq := (replay_entries (b := done.book) (w := word) book).1
  refine ⟨word,?_,fun w o => s.exact rfl⟩
  rw [← List.reverse_reverse (word.filterMap Event.entry),← eq]
  checkpoint_rfl

theorem outer_frame (xs : List Bool) :
    ∃ k l u v, Walk (program xs) .all (initial (program xs)) u (.live k [] built) ∧
      Walk (program xs) .all (.live k [] built) v (.live l [] recovered) ∧
      Owned.Preserved built recovered rootId ∧ Owned.Root built rootId ∧
      Owned.Root recovered rootId ∧ recovered.scheduled ⟨rootId,0⟩ "dropPair" = true := by
  obtain ⟨u,a,_⟩ := buildFirst xs
  obtain ⟨v,b,_⟩ := rollback xs
  exact ⟨_,_,u,v,a.path,b.path,unaffected,live_pair⟩

/- A cut through the second declaration may lie inside a destructor or
handler. Check the old slots and the lexical actions at every instruction
of this region. Keep the call stack of the two local throws observable. -/

private def oldSlots (m : Memory) :=
  (m.blocks.toList.take failedId, (List.range failedId).map (Owned.entries m))

private abbrev Snapshot := List (Option Block) × List (List String)

private def snapshot : State → Option Snapshot
  | .live _ _ m => some (oldSlots m)
  | .final _ => none

private theorem oldSlots_preserved {m : Memory} (eq : oldSlots m = oldSlots built) :
    Owned.Preserved built m rootId := by
  constructor
  intro j b _ found
  have lt : j < failedId := (Array.getElem?_eq_some_iff.mp found).choose
  have a := congrArg (fun xs => xs[j]?) (Prod.mk.inj eq).1
  have e := congrArg (fun xs => xs[j]?) (Prod.mk.inj eq).2
  simp only [List.getElem?_take_of_lt lt, Array.getElem?_toList, found] at a
  simp only [List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.some.injEq] at e
  exact ⟨a,e⟩

def suspended (k : Code) : Option ExceptionObject :=
  k.findSome? fun cmd => match cmd with
    | .propagate e => some e
    | _ => none

def original : ExceptionObject := ⟨.int,.loc ⟨thrownId,0⟩⟩

/-- Both the receiver binding and the original pending exception are
live while a leaf destructor throws and catches its own exception. -/
def InCleanup (j : Nat) (m : Memory) (k : Code) : Prop :=
  (m.lookup "this" >>= m.load) = .ok (.ptr ⟨j,0⟩) ∧ m.phaseAt j = some .destroying ∧
  suspended k = some original ∧ m.load original.loc = .ok (.num 7)

def Raises (j : Nat) (e : ExceptionObject) : State → State → Prop
  | .live (.throwValue _ .int :: k) [.num 8] m, .live (.propagate fresh :: _) [] out =>
    InCleanup j m k ∧ fresh = e ∧ out.load e.loc = .ok (.num 8)
  | _, _ => False

def Catches (j : Nat) (e : ExceptionObject) : State → State → Prop
  | .live (.propagate fresh :: .handler [(none,.block [])] [] :: .endCall "dropLeaf" .void :: k) [] m,
      .live (.exec (.block []) :: .leave :: .endCatch active :: .endCall "dropLeaf" .void :: _) [] _ =>
    InCleanup j m k ∧ fresh = e ∧ active = e ∧ m.load e.loc = .ok (.num 8)
  | _, _ => False

private def context (j : Nat) (m : Memory) (k : Code) :=
  (m.lookup "this" >>= m.load, m.phaseAt j, suspended k, m.load original.loc)

private def report (j : Nat) : State → State →
    Option ((Except Fault Value × Option Phase × Option ExceptionObject × Except Fault Value) ×
      ExceptionObject × Option ExceptionObject × Except Fault Value)
  | .live (.throwValue _ .int :: k) [.num 8] m, .live (.propagate fresh :: _) [] out =>
    some (context j m k,fresh,none,out.load fresh.loc)
  | .live (.propagate fresh :: .handler [(none,.block [])] [] :: .endCall "dropLeaf" .void :: k) [] m,
      .live (.exec (.block []) :: .leave :: .endCatch active :: .endCall "dropLeaf" .void :: _) [] _ =>
    some (context j m k,fresh,some active,m.load fresh.loc)
  | _, _ => none

private theorem raising {j : Nat} {e : ExceptionObject} {s t : State}
    (h : report j s t = some ((.ok (.ptr ⟨j,0⟩),some .destroying,some original,.ok (.num 7)),
       e,none,.ok (.num 8))) : Raises j e s t := by
  unfold report at h
  split at h
  · simp only [Option.some.injEq,Prod.mk.injEq,context] at h
    obtain ⟨same,rfl,_,load⟩ := h
    exact ⟨same,rfl,load⟩
  · simp at h
  · contradiction

private theorem catching {j : Nat} {e : ExceptionObject} {s t : State}
    (h : report j s t = some ((.ok (.ptr ⟨j,0⟩),some .destroying,some original,.ok (.num 7)),
       e,some e,.ok (.num 8))) : Catches j e s t := by
  unfold report at h
  split at h
  · simp at h
  · simp only [Option.some.injEq,Prod.mk.injEq,context] at h
    obtain ⟨same,rfl,active,load⟩ := h
    exact ⟨same,rfl,active,load⟩
  · contradiction

private def noted (j : Nat) (e : ExceptionObject) (caught : Bool) : State → State → Prop :=
  if caught then Catches j e else Raises j e

private theorem reported {j : Nat} {e : ExceptionObject} {caught : Bool} {s t : State}
    (h : report j s t = some ((.ok (.ptr ⟨j,0⟩),some .destroying,some original,.ok (.num 7)),
       e,if caught then some e else none,.ok (.num 8))) : noted j e caught s t := by
  cases caught
  · exact raising h
  · exact catching h

/-- Ordered witnesses of selected transitions. All intervening steps
are unrestricted executions of the same program. -/
def Occurs (p : Program) : State → State → List (State → State → Prop) → Prop
  | s, t, [] => Reaches p .all s t
  | s, t, Q :: qs => ∃ u v, Reaches p .all s u ∧ Step p .all u v ∧ Q u v ∧ Occurs p v t qs

private structure Interval (p : Program) (s t : State) (qs : List (State → State → Prop)) : Prop where
  events : Occurs p s t qs
  frame : ∀ u, Reaches p .all s u → snapshot u = some (oldSlots built) ∨ Reaches p .all t u

variable {p : Program} {s t : State} {qs : List (State → State → Prop)}

private theorem Interval.stop (eq : s = t) : Interval p s t [] := by
  subst t
  exact ⟨Reaches.refl,fun _ h => .inr h⟩

private theorem Interval.prepend {other : List (State → State → Prop)}
    (step : outgoing p s = [target p s]) (same : snapshot s = some (oldSlots built))
    (rest : Interval p (target p s) t qs)
    (add : Step p .all s (target p s) → Occurs p s t other) : Interval p s t other := by
  refine ⟨add (mem_outgoing.mp (by rw [step]; exact .head _)),?_⟩
  intro u path
  cases path with
  | refl => exact .inl same
  | cons edge tail =>
    have mem := mem_outgoing.mpr edge
    rw [step] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact rest.frame _ tail

private theorem Interval.next
    (step : outgoing p s = [target p s]) (same : snapshot s = some (oldSlots built))
    (rest : Interval p (target p s) t qs) : Interval p s t qs := by
  apply rest.prepend step same
  intro edge
  have passed := rest.events
  cases qs with
  | nil => exact Reaches.cons edge passed
  | cons =>
    obtain ⟨u,v,pre,st,hit,last⟩ := passed
    exact ⟨u,v,.cons edge pre,st,hit,last⟩

private theorem Interval.hit {j : Nat} {e : ExceptionObject} {caught : Bool}
    (hit : report j s (target p s) = some
      ((.ok (.ptr ⟨j,0⟩),some .destroying,some original,.ok (.num 7)),
       e,if caught then some e else none,.ok (.num 8)))
    (step : outgoing p s = [target p s]) (same : snapshot s = some (oldSlots built))
    (rest : Interval p (target p s) t qs) : Interval p s t (noted j e caught :: qs) :=
  rest.prepend step same fun edge => ⟨_,_,.refl,edge,reported hit,rest.events⟩

/- Group the conversion proofs between observations. Each group still
checks each individual source snapshot and all legal successors. -/
private structure Group (α : Type) where
  stop : Program → State → State
  read : Program → State → α
  expected : α
  sound : ∀ {p s t qs}, read p s = expected →
    Interval p (stop p s) t qs → Interval p s t qs

private def pause : State → Bool
  | .live (.throwValue .. :: _) [.num 8] _
  | .live (.propagate _ :: .handler .. :: .endCall "dropLeaf" .. :: _) _ _ => true
  | _ => false

private def one : Group (Option Snapshot) where
  stop := target
  read p s := if pause s then none else
    match outgoing p s with
    | [_] => snapshot s
    | _ => none
  expected := some (oldSlots built)
  sound := by
    intro p s t qs eq rest
    split at eq
    · contradiction
    split at eq
    · rename_i h
      exact .next (by unfold target; rw [h]; rfl) eq rest
    · contradiction

private def double {α : Type} (b : Group α) : Group (α × α) where
  stop p s := b.stop p (b.stop p s)
  read p s := (b.read p s,b.read p (b.stop p s))
  expected := (b.expected,b.expected)
  sound := fun eq rest => b.sound (Prod.mk.inj eq).1 (b.sound (Prod.mk.inj eq).2 rest)

private theorem group {α : Type} (b : Group α) (eq : b.read p s = b.expected)
    (rest : Interval p (b.stop p s) t qs) : Interval p s t qs :=
  b.sound eq rest

private def innerEx (n : Nat) : ExceptionObject := ⟨.int,.loc ⟨thrownId+n,0⟩⟩

def localEvents (r l : ExceptionObject) : List (State → State → Prop) :=
  [Raises (failedId+2) r, Catches (failedId+2) r, Raises (failedId+1) l, Catches (failedId+1) l]

private theorem throughRollback (xs : List Bool) :
    Interval (program xs) (beforeTry xs).state (atHandler xs).state
      (localEvents (innerEx 2) (innerEx 4)) := by
  change Interval (program xs) (beforeTry xs).state (atHandler xs).state
    [noted (failedId+2) (innerEx 2) false,noted (failedId+2) (innerEx 2) true,
     noted (failedId+1) (innerEx 4) false,noted (failedId+1) (innerEx 4) true]
  repeat first
    | (refine Interval.stop ?_; local_eq)
    | (refine group (double (double (double (double one)))) ?_ ?_; local_eq)
    | (refine group (double (double one)) ?_ ?_; local_eq)
    | (refine group one ?_ ?_; local_eq)
    | (refine Interval.hit ?_ ?_ ?_ ?_
       · local_eq
       · local_eq
       · local_eq)
    | (refine Interval.next ?_ ?_ ?_
       · local_eq
       · local_eq)

private theorem no_loop (acc : Acc (fun t s => Step p .all s t) s) :
    ∀ u, Step p .all s u → ¬ Reaches p .all u s := by
  induction acc with
  | intro s _ ih =>
    intro u st back
    cases back with
    | refl => exact ih _ st _ st .refl
    | cons edge tail => exact ih _ st _ edge (tail.trans (.cons st .refl))

private theorem same_cut (acc : Acc (fun t s => Step p .all s t) s)
    (out : Reaches p .all s t) (back : Reaches p .all t s) : t = s := by
  cases out with
  | refl => rfl
  | cons edge tail => exact (no_loop acc _ edge (tail.trans back)).elim

def rollbackStart (xs : List Bool) : State := (beforeTry xs).state
def rollbackEnd (xs : List Bool) : State := (atHandler xs).state

private theorem oldSlots_actions {m : Memory} (eq : oldSlots m = oldSlots built) :
    m.memberActions (.loc ⟨rootId,0⟩) =
      [("dropLeaf",.loc ⟨rootId+2,0⟩),("dropLeaf",.loc ⟨rootId+1,0⟩)] := by
  have same (j : Nat) (lt : j < failedId) : m.blocks[j]? = built.blocks[j]? := by
    have h := congrArg (fun xs => xs[j]?) (Prod.mk.inj eq).1
    simpa only [List.getElem?_take_of_lt lt, Array.getElem?_toList] using h
  have root : m.blocks[rootId]? = some (some pairBlock) := same _ (by decide)
  have l : m.blocks[rootId+1]? = some (some (leafBlock (rootId+4) 0)) := same _ (by decide)
  have r : m.blocks[rootId+2]? = some (some (leafBlock (rootId+7) 4)) := same _ (by decide)
  simp [Memory.memberActions,Memory.fieldActions,root,pairBlock,l,r,leafBlock,guard]

/-- Every actual intermediate state, including both endpoints, retains
the earlier owner's storage, registration and right-before-left actions.
Accessibility rules out leaving the handler and then reentering it. -/
theorem outer_frame_at (xs : List Bool) {k vs m}
    (pre : Reaches (program xs) .all (rollbackStart xs) (.live k vs m))
    (post : Reaches (program xs) .all (.live k vs m) (rollbackEnd xs)) :
    Owned.Preserved built m rootId ∧ Owned.Root m rootId ∧
    m.scheduled ⟨rootId,0⟩ "dropPair" = true ∧
    m.memberActions (.loc ⟨rootId,0⟩) =
      [("dropLeaf",.loc ⟨rootId+2,0⟩),("dropLeaf",.loc ⟨rootId+1,0⟩)] := by
  have eq : oldSlots m = oldSlots built := by
    rcases (throughRollback xs).frame _ pre with ok | back
    · exact Option.some.inj ok
    · obtain ⟨_,tail,_⟩ := (handler xs xs).trans (returnFirst xs)
      have acc := (tail.closed (by checkpoint_rfl) (o := .normal 1) rfl).terminates
      have same := same_cut acc back post
      cases same
      checkpoint_rfl
  have keep := oldSlots_preserved eq
  refine ⟨keep,(keep.owner ⟨live_pair.1,.self⟩).1,?_,oldSlots_actions eq⟩
  rw [keep.registrations .self (b := pairBlock) rfl]
  checkpoint_rfl

/-- The two rollback destructors catch distinct exceptions while the
constructor's original exception is suspended. The same run reaches the
outer handler, which can read either surviving leaf. -/
theorem local_catches (xs : List Bool) :
    Reaches (program xs) .all (initial (program xs)) (rollbackStart xs) ∧
    ∃ r l : ExceptionObject, r.loc ≠ l.loc ∧ r.loc ≠ original.loc ∧ l.loc ≠ original.loc ∧
      Occurs (program xs) (rollbackStart xs) (rollbackEnd xs) (localEvents r l) := by
  obtain ⟨_,start,_⟩ := buildFirst xs
  refine ⟨start.path.reaches,innerEx 2,innerEx 4,?_,?_,?_,(throughRollback xs).events⟩
  all_goals intro bad; cases bad

end Theseus.OwnedExample
