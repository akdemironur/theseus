import Init

/-! Supplied arithmetic vocabulary. Each declaration is a direct
specialization-free reference to a general integer law. -/
namespace InputMath

theorem product {a b c d : Int} (hac : a ≤ c) (hbd : b ≤ d) (nn_b : 0 ≤ b) (nn_c : 0 ≤ c) :
    a * b ≤ c * d := Int.mul_le_mul hac hbd nn_b nn_c

theorem nonnegative {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

#print axioms product
#print axioms nonnegative
end InputMath
