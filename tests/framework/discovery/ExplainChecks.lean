import Theseus.Framework.DiscoverExplain
import Strength
import Exploration

/-! Diagnose implications dropped during inference for three selected
    calls. Only the exit regression states a different postcondition. -/
namespace ExplainChecks
open Theseus Framework Framework.Buffer Discovery Failure

set_option maxHeartbeats 6000000

#cpp_discovery_rows Examples.Overshoot.selected on "step" from 9 take 2
cpp_explain_discovery initial from Strength.Affine.selected on "entry" 0 within 1
cpp_explain_discovery secondEdge from Examples.Weight.selected on "step" 12 within 2
cpp_explain_discovery weakened from Examples.Overshoot.selected on "step" 10 within 64

namespace Exact
def selected := Examples.Overshoot.selected
def allowed := Examples.Overshoot.allowed
def result : Mutable.Post := fun xs _ a v => a = xs ∧ v = .num xs.length
end Exact

cpp_explain_discovery exactEnd from Exact.selected on "exit" 0 within 50

/- The two weigh paths add two and one respectively. On the second
   path the resulting total is too small for twice the new cursor. -/
theorem path :
    Explain.Refuted Examples.Weight.selected secondEdge.query [1,0,0,0] :=
  secondEdge

theorem later :
    Explain.Refuted Examples.Overshoot.selected weakened.query [2,0,1] :=
  weakened

theorem exits :
    Explain.Refuted Examples.Overshoot.selected exactEnd.query [0,0,1] :=
  exactEnd

/-- Record the weakened pool for the second round and the actual
    source-level branch index for the data-dependent example. -/
example : (match weakened.query.attempt with
  | .step 1 0 0 hs f => hs.length = 10 ∧ f.coeffs = [0,0,1] ∧ f.bias = -3
  | _ => False) := ⟨rfl,rfl,rfl⟩

example : (match secondEdge.query.attempt with
  | .step 0 1 1 hs f => hs.length = 66 ∧ f.coeffs = [0,0,2,-1] ∧ f.bias = 0
  | _ => False) := ⟨rfl,rfl,rfl⟩

#print axioms initial
#print axioms path
#print axioms later
#print axioms exits

end ExplainChecks
