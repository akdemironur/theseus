import Count
import Compare
import Theseus.Framework.Revalidate

/-! Reuse the miss and cursor proof inside the changed signed-pointer
    hit_count loop. The hit arm receives a new local proof. Neither
    assembled child is a standalone declaration. -/
namespace Count.Replay
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework.Revalidate
open Pair.Edits (newCount)

structure Args where
  s : Site
  m : Memory
  i : Nat
  n : Int
  x : Int
  y : Int
  c : Block
  b : Block

structure Ready (a : Args) : Prop where
  cursor : Cursor a.s a.m a.i a.c
  input : Readable a.s a.m a.i a.x a.y
  count : Counter a.s a.m a.n a.b
  bounds : Bounds a.s a.i a.n
  more : a.i < a.s.limit

def test : Task :=
  ⟨``Readable.compare,[0,1,2],[(0,.read),(1,.read),(2,.read)],[],[.value],0⟩
def step : Task :=
  ⟨``Cursor.advance,[0,1],[(0,.write),(1,.read)],[],[.value],0⟩
def comparison : Candidate := ⟨``Readable.compare,test,10,2⟩
def increment : Candidate := ⟨``Cursor.advance,step,10,1⟩
def policy : Revalidate.Policy :=
  ⟨[⟨``Cursor.test,{test with mode := ``Cursor.test},10,1⟩,comparison,increment],[],3⟩

def atNode := Plan.site selected.key 9

def plan : Plan :=
  .both (.both (atNode [1,1,0,0]) (atNode [1,1,0,2]))
    (.both (atNode [1,1,1,0]) (.both (.search test) (.search step)))

def world (a : Args) (p : Program) : World Args :=
  ⟨p,policy,a,[some (it.id,it.ty),some (stop.id,stop.ty),some (key.id,key.ty),
    some (hits.id,hits.ty)]⟩

theorem fixed (a : Args) (p : Program) : (world a p).Settled := by
  simp [World.Settled,world]

/-- The receipt retains syntax and selected rule IDs, with no proof term. -/
def prior (a : Args) : Plan.Receipt Args plan :=
  ⟨a,(world a Pair.a).substitution,plan.capture (world a Pair.a),
    ((focus Pair.a selected.key 9 [1,1,0,0],focus Pair.a selected.key 9 [1,1,0,2]),
     focus Pair.a selected.key 9 [1,1,1,0],some comparison,some increment)⟩

def pos (e : Expr) : Option Focus :=
  some ⟨selected.key,selected.fn.params,selected.signature,.expr e⟩

structure Miss (a : Args) (ans : plan.Answer) : Prop where
  sites : ans.1.1 = pos compareExpr ∧
    ans.1.2 = some ⟨selected.key,selected.fn.params,selected.signature,.stmt miss⟩ ∧
    ans.2.1 = pos stepExpr
  rules : ans.2.2 = (some comparison,some increment)
  branch : a.x ≠ a.y → ∀ (p : Program) (other : Stmt),
    Exec p (.block [.branch compareExpr other miss,.eval stepExpr]) a.m (moved a.m a.s a.i a.c)
  progress : Cursor a.s (moved a.m a.s a.i a.c) (a.i+1)
    (saved a.c a.s.cursor (.ptr (a.s.array.addr (a.i+1))))
  count : Counter a.s (moved a.m a.s a.i a.c) a.n a.b
  bound : Bounds a.s (a.i+1) a.n
  changes : Changes a.m (moved a.m a.s a.i a.c) 0 (· = a.s.cursor.block)

def law : Plan.Law Args plan := ⟨Ready,Miss⟩

def edited : Stmt :=
  match (Occurrence.Node.stmt newCount.fn.body).atPath [1,1] with
  | some (.stmt s) => s
  | _ => .skip

def replacement : Stmt :=
  match (Occurrence.Node.stmt newCount.fn.body).atPath [1,1,0,1] with
  | some (.stmt s) => s
  | _ => .skip

def actual : Occurrence.At Pair.editA ⟨``Pair.editA,[1,1]⟩ selected.key selected.signature 9
    (.stmt edited) := ⟨newCount,rfl,rfl,rfl,rfl⟩

def original : Occurrence.At Pair.a ⟨``Pair.a,[1,1]⟩ selected.key selected.signature 9
    (.stmt body) := ⟨selected,rfl,rfl,rfl,rfl⟩

theorem changed : body ≠ edited := by
  intro equality
  have child := congrArg (fun s => (Occurrence.Node.stmt s).atPath [0,1,0,0]) equality
  have different : some (Occurrence.Node.expr bump) =
      some (.expr (Pair.Edits.newHit hits.id)) := child
  cases different

/-- The same judgment is required for both imports, including signed
    bounds, concrete updates and exact zero additional slots. -/
def Iteration (a : Args) (p : Program) (body : Stmt) : Prop :=
  let hit := a.x = a.y
  let mid := if hit then increased a.m a.s a.n a.b else a.m
  let out := moved mid a.s a.i a.c
  let n := if hit then a.n + 1 else a.n
  Exec p body a.m out ∧
  Cursor a.s out (a.i+1) (saved a.c a.s.cursor (.ptr (a.s.array.addr (a.i+1)))) ∧
  Counter a.s out n (if hit then saved a.b a.s.count (.num (a.n+1)) else a.b) ∧
  Bounds a.s (a.i+1) n ∧
  Changes a.m out 0 (fun j => (hit ∧ j = a.s.count.block) ∨ j = a.s.cursor.block)

theorem parent (a : Args) (ready : Ready a) :
    Iteration a Pair.a body ∧ Iteration a Pair.editA edited ∧
    plan.resolve (world a Pair.editA) = (prior a).answer := by
  have old : Plan.Checked law (world a Pair.a) (prior a) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have r : Ready a := facts
    refine Miss.mk ⟨rfl,rfl,rfl⟩ rfl ?_ (r.cursor.progress r.more)
      (r.count.afterMove a.c a.i) (r.bounds.skipped r.more) r.cursor.missFrame
    intro ne p other
    refine sequence (mid := a.m) ?_ (r.cursor.enter.advance r.more)
    exact choose (r.input.enter.compare (r.cursor.enter.read r.more r.input.enter)) (no ne) skip
  have current : Plan.Matches (world a Pair.editA) (prior a) :=
    ⟨fixed _ _,rfl,rfl,rfl⟩
  have before : Miss a (prior a).answer := old.proof ready
  obtain ⟨agrees,_,restored⟩ := old.use current ready
  have after : Miss a (prior a).answer := restored
  refine ⟨?_,?_,agrees⟩
  · by_cases eq : a.x = a.y
    · simp only [Iteration,eq,↓reduceIte,true_and]
      have cursor := ready.cursor.afterCount ready.count
      refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove a.c a.i,
        ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
      refine sequence (mid := increased a.m a.s a.n a.b) ?_ (cursor.enter.advance ready.more)
      refine choose (ready.input.enter.compare
        (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
      exact scopeOne (ready.count.enter.enter.increment (ready.bounds.safe ready.more))
    · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
      exact ⟨before.branch eq _ hit,before.progress,before.count,before.bound,before.changes⟩
  · by_cases eq : a.x = a.y
    · simp only [Iteration,eq,↓reduceIte,true_and]
      have cursor := ready.cursor.afterCount ready.count
      refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove a.c a.i,
        ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
      refine sequence (mid := increased a.m a.s a.n a.b) ?_ (cursor.enter.advance ready.more)
      refine choose (ready.input.enter.compare
        (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
      let c := ready.count.enter.enter
      exact scopeOne (c.assign (ready.bounds.safe ready.more)
        c.target c.read Eval.lit rfl (fun _ _ => rfl))
    · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
      exact ⟨after.branch eq _ replacement,after.progress,after.count,after.bound,after.changes⟩

#print axioms parent
#print axioms actual
#print axioms changed

end Count.Replay
