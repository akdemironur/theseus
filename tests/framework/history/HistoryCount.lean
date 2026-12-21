import HistBind
import HistMove
import ReuseCount
import Theseus.Framework.ProofRecall

/-! A parameter rename keeps the generated binding but shifts the hit
expression three columns. A subsequent line insertion also moves the
comparison. These are different dependency cuts. -/
namespace Count.Replay.History
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework.Revalidate

def bound := cpp_select% (select Pair.histBind_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))
def movedDef := cpp_select% (select Pair.histMove_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))

def update : Expr :=
  .unary (Pair.Edits.countLoc "24" .lvalue) "++" false
    (.var (Pair.Edits.countLoc "26" .lvalue) hits.id)
def branch := Stmt.block [.eval update]
def current := Stmt.block [.branch compareExpr branch miss,.eval stepExpr]

def site : Occurrence.At Pair.histBind ⟨``Pair.histBind,[1,1]⟩ selected.key selected.signature 9
    (.stmt current) := ⟨bound,rfl,rfl,rfl,rfl⟩

theorem renamed (a : Args) (ready : Ready a) :
    site.decl.fn.params = selected.fn.params ∧
    plan.resolve (world a Pair.histBind) = (prior a).answer ∧
    Iteration a Pair.histBind current := by
  have old : Plan.Checked law (world a Pair.a) (prior a) :=
    cpp_reopen% "count.dag.json" a
  have same : Plan.Matches (world a Pair.histBind) (prior a) :=
    ⟨fixed _ _,rfl,rfl,rfl⟩
  obtain ⟨agrees,_,proof⟩ := old.use same ready
  have restored : Miss a (prior a).answer := proof
  refine ⟨rfl,agrees,?_⟩
  by_cases eq : a.x = a.y
  · simp only [Iteration,eq,↓reduceIte,true_and]
    have cursor := ready.cursor.afterCount ready.count
    refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove a.c a.i,
      ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
    refine sequence (mid := increased a.m a.s a.n a.b) ?_ (cursor.enter.advance ready.more)
    refine choose (ready.input.enter.compare
      (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
    let h := ready.count.enter.enter
    apply scopeOne (e := update)
    exact Eval.preinc (Eval.var h.lookup) rfl h.value.modifiable (h.value.load (by simp))
      (ready.bounds.safe ready.more) (h.value.write _)
  · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
    exact ⟨restored.branch eq _ branch,restored.progress,restored.count,
      restored.bound,restored.changes⟩

def label : Option Focus → String
  | some ⟨_,_,_,.expr e⟩ => e.info.atLoc
  | _ => ""

theorem relocated (a : Args) :
    movedDef.key = bound.key ∧ movedDef.signature = bound.signature ∧
    label (plan.capture (world a Pair.histBind)).1.1 = "examples/deterministic/count.hpp:22:9" ∧
    label (plan.capture (world a Pair.histMove)).1.1 = "examples/deterministic/count.hpp:23:9" ∧
    ¬Plan.Matches (world a Pair.histMove) (prior a) := by
  refine ⟨rfl,rfl,rfl,rfl,fun h => ?_⟩
  have bad : "examples/deterministic/count.hpp:23:9" = "examples/deterministic/count.hpp:22:9" :=
    congrArg (fun x : plan.Inputs => label x.1.1) h.reads
  contradiction

#print axioms renamed
#print axioms relocated
end Count.Replay.History
