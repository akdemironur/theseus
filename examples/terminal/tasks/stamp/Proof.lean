import Tasks
import Theseus.Library.Execution

namespace App
open Theseus Logic

theorem linked : Header.Linked library program := by constructor <;> first | rfl | decide
theorem safety : VerifiedMain program (· = 42) (fun _ => False) :=
  TaskResults.Client rfl linked
theorem reach : OutcomeOf program (.normal 42) :=
  Library.Execution.witness 600 (by decide +kernel)

theorem result : Claim program :=
  ⟨linked, TaskResults.Provider linked, safety, safety.normal,
    fun _ => ⟨safety.only, fun h => h.symm ▸ reach⟩⟩

end App
