import tests.framework.AuditModules
import CellChecks
import Exploration

namespace CellAudit
open Lean Theseus Framework Framework.Buffer Mutable Concrete Tests
open CellExamples

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

/-- The ordinary all-input proof checks the same result with permission
    to write every cell. Restricting permission alone breaks the call. -/
theorem positive : specimen First.selected First.allowed allCells First.result :=
  ⟨(Flow.discover First.selected.fn).toOption.getD default, rfl, Examples.Back.correct⟩

namespace All
def selected := First.selected
def allowed := First.allowed
def writes := allCells
def result := First.result
end All

/-- error: inconclusive, check the domain, index, frame and postcondition at cell 1 = 1 -/
#guard_msgs in
cpp_refute_cell valid from All.selected input [0,7] key 0 at 1 within 256

-- The chosen location can change. The violation is at another index.
/-- error: inconclusive, check the domain, index, frame and postcondition at cell 0 = 0 -/
#guard_msgs in
cpp_refute_cell permitted from First.selected input [7,7] key 0 at 0 within 256

-- A zero-length borrow has a live allocation but no readable index.
example : ¬ DisprovesAt Shift.selected Shift.allowed Shift.writes Shift.result [] 0 0 0 :=
  fun h => Nat.lt_irrefl 0 h.2.2.2.1

/-- error: inconclusive, check the domain, index, frame and postcondition at cell 0 = 0 -/
#guard_msgs in
cpp_refute_cell empty from Shift.selected input [] key 0 at 0 within 128

/-- error: no normal cell observation within 192 steps -/
#guard_msgs in
cpp_refute_cell pastEnd from Shift.selected input [7] key 0 at 1 within 192

/-- error: no normal cell observation within 1 steps -/
#guard_msgs in
cpp_refute_cell cutoff from First.selected input [7] key 0 at 0 within 1

#print axioms positive
#print axioms consequenceAt
#print axioms checkedAt

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [`valid,`permitted,`empty,`pastEnd,`cutoff] do
    if env.contains (`CellAudit ++ n) then throwError "leaked result {n}"
  let required := [``checkedAt,``consequenceAt,``executesAt,``Logic.Indexed.slice.lookup,
    ``run_sound,``Logic.wp_walk,``Logic.Indexed.issue_checked,``Mutable.Contract,``Flow.discover]
  let blocked := [``Examples.Back.correct,``Examples.Classify.correct,``CellAudit.positive,
    ``Concrete.checked,``Concrete.consequence,``Discovery.Explain.checked,``Discovery.suggest,``Concrete.sample]
  for (claim, source) in [(``CellExamples.frame,``First.selected),
      (``shifted,``Shift.selected),(``negative,``Reverse.selected)] do
    checkPass env [claim] blocked (source :: required)
  checkPass env [``positive] [``checkedAt,``Concrete.sample,``consequenceAt]
    [``Examples.Back.correct,``Mutable.Contract]
  logInfo "checked cell observations, frame control and rejected witnesses"

end CellAudit
