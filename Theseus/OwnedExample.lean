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

private def rootId := (default : Memory).blocks.size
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

private def failedId := built.blocks.size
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

end Theseus.OwnedExample
