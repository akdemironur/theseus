import tests.framework.AuditModules
import ConcreteChecks
import Exploration

namespace ConcreteAudit
open Lean Theseus Framework Framework.Buffer Mutable Concrete Tests
open CallExamples InspectChecks

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- The same predicate tested by the negative command is inhabited for
    the valid contract, by the ordinary universal discovery theorem. -/
theorem positive : specimen Range.selected Range.allowed Range.writes Range.result :=
  ⟨(Flow.discover Range.selected.fn).toOption.getD default, rfl, Examples.Overshoot.correct⟩

/-- error: inconclusive, check the input domain, call layout and postcondition at return 3 -/
#guard_msgs in
cpp_refute_call valid from Range.selected input [0] key 0 within 96

/-- Exact length holds on the empty input, even for the wrong proposal. -/
example : ¬ Disproves Exact.selected Exact.allowed Exact.writes Exact.result [] 0 0 := by
  intro h
  exact h.2.2.2.1 [] ⟨rfl,rfl⟩ rfl

/-- error: inconclusive, check the input domain, call layout and postcondition at return 0 -/
#guard_msgs in
cpp_refute_call empty from Exact.selected input [] key 0 within 96

/-- error: no normal return within 1 steps -/
#guard_msgs in
cpp_refute_call cutoff from Exact.selected input [0] key 0 within 1

/-- error: call budget exceeds 1024 steps -/
#guard_msgs in
cpp_refute_call overBudget from Exact.selected input [0] key 0 within 1025

namespace Excluded
def selected := Exact.selected
def allowed (xs : List Int) (_ : Int) := xs.length = 0
def writes := Exact.writes
def result := Exact.result
end Excluded

/-- error: inconclusive, check the input domain, call layout and postcondition at return 3 -/
#guard_msgs in
cpp_refute_call forbidden from Excluded.selected input [0] key 0 within 96

/-- error: inconclusive, check the input domain, call layout and postcondition at return 3 -/
#guard_msgs in
cpp_refute_call outOfRange from Exact.selected input [2147483648] key 0 within 96

#print axioms positive
#print axioms consequence
#print axioms Concrete.checked

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [`valid,`empty,`cutoff,`overBudget,`forbidden,`outOfRange] do
    if env.contains (`ConcreteAudit ++ n) then throwError "leaked result {n}"
  let required := [``Concrete.checked,``Concrete.consequence,``Concrete.executes,
    ``run_sound,``Logic.wp_walk,``Logic.Indexed.issue_checked,``Mutable.Contract,``Flow.discover]
  let prior := [``Examples.Overshoot.correct,``Examples.Weight.correct,``Examples.Classify.correct]
  let blocked := prior ++ [``InspectChecks.wrongEnd,``InspectChecks.three,``InspectChecks.contrast,
    ``InspectChecks.secondEdge,``Discovery.Explain.checked,``Discovery.suggest,``Concrete.sample]
  for (claim, source) in [(``overshoot,``Exact.selected),(``mixed,``Double.selected),
      (``CallExamples.short,``More.selected),(``another,``More.selected)] do
    checkPass env [claim] blocked (source :: required)
  checkPass env [``positive] [``Concrete.checked,``Concrete.sample,``Concrete.consequence]
    [``Examples.Overshoot.correct,``Mutable.Contract]
  logInfo "checked imported call counterexamples, positive contract and failed claims"

end ConcreteAudit
