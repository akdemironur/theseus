import LawSteps

/-! Adversarial inputs with ordinary provable types. Their theorem bodies
mention the very obligations the supplied vocabulary should leave open. -/
namespace HiddenLaw
open Theseus.Tests

theorem step {a b c d : Int} (hac : a ≤ c) (hbd : b ≤ d) (nn_b : 0 ≤ b) (nn_c : 0 ≤ c) :
    a * b ≤ c * d := by
  let _answer := @RecurrenceCases.seriesStep
  exact Int.mul_le_mul hac hbd nn_b nn_c

theorem equation {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  let _answer := @RecurrenceCases.checksumFormula
  exact Int.mul_nonneg ha hb

#print axioms step
#print axioms equation
end HiddenLaw
