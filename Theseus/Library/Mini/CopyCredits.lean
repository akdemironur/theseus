import Theseus.Library.Mini.CopyBudget

/-! Counter arithmetic shared between copy-loop execution and clients
observing the rollback through the public destruction counter. -/
namespace Theseus.Library.Mini.Copy
variable {b c : Budget} {n : Nat}

def Debited (a : Int) (n : Nat) (z : Int) :=
  a < 0 ∧ z = a ∨ 0 ≤ a ∧ 0 ≤ z ∧ z = a - n

theorem Passed.balance (h : Passed b n c) :
    Debited b.allocations n c.allocations ∧ Debited b.copies n c.copies ∧
      c.destroyed = b.destroyed := by
  induction h with
  | nil => unfold Debited; omega
  | @step b c n a x _ ih =>
    by_cases pos : 0 < b.allocations <;> by_cases more : 0 < b.copies <;>
      simp only [Append.nextBudget,Budget.spend,Budget.left,Budget.replace,Debited,pos,more,
        ite_true,ite_false] at ih ⊢ <;> omega

end Theseus.Library.Mini.Copy

namespace Theseus.Library.Mini.Caller

theorem destruction_bill (b : Budget) (xs : List Item)
    (fit : b.destroyed+xs.length ≤ 2147483647) :
    counted b xs = {b with destroyed := b.destroyed+xs.length} := by
  unfold counted
  rw [← List.length_reverse] at fit ⊢
  generalize xs.reverse = list at *
  induction list generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,List.foldl_cons] at fit ⊢
    have before : b.destroyed < 2147483647 := by omega
    rw [Budget.record, ite_eq_left before, ih _ (by simp only; omega)]
    simp only [Budget.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

end Theseus.Library.Mini.Caller
