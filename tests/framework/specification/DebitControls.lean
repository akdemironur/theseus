import DebitBody
import DebitGood
import DebitQuestions

namespace Debit
open Theseus Logic Framework.SpecCheck

theorem noWrongObservation : ¬Checks source exactly (.witness 5 2) := by
  intro bad
  have eq : (2 : Int) = 1 := bad.2.1
  contradiction

theorem noPromotion : Checks source weak (.permission 5 2) ∧ ¬source.Actual 5 2 := by
  refine ⟨tooWeak,fun path => ?_⟩
  have eq : (2 : Int) = 1 := fixed 5 2 five path
  contradiction

/-- Neither a search notice nor a survived input is a disproof. -/
theorem disjoint :
    (Test.survival (I := Int) (O := Int) 5 1).status ≠ .contractCounterexample ∧
    (Test.permission (I := Int) (O := Int) 5 2).status ≠ .executionWitness := by
  decide

theorem noSpuriousDefect : ¬Checks source exactly (.counterexample 5 1) := by
  intro bad
  exact refuted bad fixed

example : Checks source exactly (.witness 5 1) := by
  fail_if_success exact Notice.unknownEquivalence
  fail_if_success exact Notice.timeout
  fail_if_success exact tooWeak
  exact positive

/-- A probe which saw no edge contributes no negative theorem. -/
theorem noInference :
    probe source.program source.site false 0 (initial source.program) = false ∧
    source.Took false := ⟨rfl,tookElse⟩

end Debit
