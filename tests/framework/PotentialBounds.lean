import Potential

/-! The finite search tests an exact criterion for this two-parameter
    family. A full push at length two and retirement at half capacity
    already force the two inequalities. -/
namespace Theseus.Tests.MiniPotential
open Framework.Potential Library Library.Mini

def Covers (c : Coeff) :=
  ∀ n cap call, Paid (phi c) (quote c n cap call)

theorem necessary {c : Coeff} (works : Covers c) :
    9 ≤ 3*c.1 ∧ 2 ≤ c.2 := by
  have full := works 2 2 (.push Budget.initial)
  have close := works 1 2 .destroy
  change Paid (phi c) (replace c 2 2 4 1 26) at full
  change Paid (phi c) (retire 1 2) at close
  simp only [Paid,replace,retire,phi] at full close
  constructor <;> omega

theorem criterion (c : Coeff) : acceptable c = true ↔ Covers c := by
  unfold acceptable
  rw [decide_eq_true_eq]
  exact ⟨fun h _ _ => explicit h,necessary⟩

theorem least : Covers derived ∧
    ∀ c, Covers c → derived.1 ≤ c.1 ∧ derived.2 ≤ c.2 := by
  refine ⟨fun _ _ => automatic,?_⟩
  intro c h
  obtain ⟨a,b⟩ := necessary h
  rw [coefficients]
  exact ⟨by change 3 ≤ c.1; omega,b⟩

theorem rejectFirst : ¬ Covers (2,2) := fun h =>
  (by decide : ¬ 9 ≤ 3*2) (necessary h).1

theorem rejectSecond : ¬ Covers (3,1) := fun h =>
  (by decide : ¬ 2 ≤ 1) (necessary h).2

theorem matched {n cap : Nat} (call : Call) :
    quote derived n cap call = quote (3,2) n cap call := by
  rw [coefficients]

#print axioms necessary
#print axioms criterion
#print axioms least
#print axioms rejectFirst
#print axioms rejectSecond
#print axioms matched

end Theseus.Tests.MiniPotential
