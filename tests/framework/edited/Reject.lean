import PriorA
import BadClientAB
import Reselect
import Theseus.Library.Execution

/-! These two new input modules are generated in separate source roots.
The stale prefix still has the same operation key. The incompatible edit
has the same member occurrence as the new implementation but adds two. -/
namespace Edited
open Theseus Theseus.Framework Theseus.Logic

def prior := cpp_select%
  (select Pair.priorA_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def bad := cpp_select%
  (select Pair.badClientAB_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))

theorem movedPosition :
    prior.key = current.key ∧ prior.signature = current.signature ∧
    readSite prior stale = some (Accumulator.valueDef.field.id,
      "examples/deterministic/a/accumulator.hpp:12:13") ∧
    readSite prior moved = none ∧ prior.fn ≠ current.fn := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro eq
  have atRead := congrArg (fun f : Func => (Occurrence.Node.stmt f.body).atPath moved) eq
  have impossible : (none : Option Occurrence.Node) = some _ := atRead
  contradiction

theorem rejectOldPrefix : ¬ Header.Linked Pair.priorA Pair.clientAB := by
  intro old
  have clash := old.function prior.found
  change Pair.clientAB.funcs.find? (·.name == current.key) = some prior.fn at clash
  rw [current.found] at clash
  exact movedPosition.2.2.2.2 (Option.some.inj clash.symm)

theorem fixedCaller :
    Pair.clientAB.funcs[19]? = Pair.badClientAB.funcs[19]? ∧
    current.key = bad.key ∧ current.signature = bad.signature ∧
    readSite bad moved = readSite current moved := ⟨rfl,rfl,rfl,rfl⟩

theorem rejectIncompatible : ¬ Header.Linked Pair.ab Pair.badClientAB := by
  intro wrong
  have clash := wrong.function assembled.found
  change Pair.badClientAB.funcs.find? (·.name == bad.key) = some assembled.fn at clash
  rw [bad.found] at clash
  have differ := congrArg (fun f : Func => (Occurrence.Node.stmt f.body).atPath [0,1,0,1,0])
    (Option.some.inj clash)
  let literal : Option Occurrence.Node → Int
    | some (.expr (.lit _ n)) => n
    | _ => 0
  have absurd : (2 : Int) = 1 := congrArg literal differ
  contradiction

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem goodResult : OutcomeOf Pair.clientAB (.normal 7) :=
  Library.Execution.witness 512 (by decide +kernel)
theorem changedResult : OutcomeOf Pair.badClientAB (.normal 8) :=
  Library.Execution.witness 512 (by decide +kernel)
theorem refuted : ¬ VerifiedMain Pair.badClientAB (· = 7) (fun _ => False) := by
  intro claim
  have impossible : (8 : Int) = 7 := Outcome.normal.inj (VerifiedMain.only claim changedResult)
  contradiction

end Edited
