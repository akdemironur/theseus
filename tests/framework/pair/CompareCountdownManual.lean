import CompareCountdownPrivate

/-! Supply the representation and the simulation by hand. -/
namespace Accumulator.Comparison
open Theseus Framework

theorem record : Laws device Equal.remaining where
  exactCost := rfl
  input n h := by
    simp only [device,decide_eq_true_eq,Equal.remaining]
    unfold Bound at h
    omega
  advance n _ := by
    change Equal.spend (Equal.remaining n) = _
    unfold Equal.spend Equal.remaining next
    split <;> split <;> omega
  total _ _ := List.cons_ne_nil _ _
  output n _ z mem := by
    simp only [device,List.mem_singleton,Equal.remaining] at mem
    rw [mem]
    unfold answer
    split <;> split <;> omega
  observer n _ := by
    change 10 - (10 - n) = n
    omega
  footprint n _ permit := by
    simp only [device,decide_eq_true_eq,Equal.remaining] at permit
    omega

theorem manual {p : Program} (link : Header.Linked Pair.equalA p) :
    Spec p Equal.advance.key Equal.get.key Equal.view :=
  install (selected link) record

#print axioms record
#print axioms manual
end Accumulator.Comparison
