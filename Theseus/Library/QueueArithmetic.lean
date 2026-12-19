import Theseus.Library.QueueModel
import Theseus.Logic.Int

/-! Remainder in Theseus checks the quotient as well. Discharge both checks
using nonnegative operands. The bound for queue.hpp covers the addition
before remainder, the advancing head, and both changes to the count. -/

namespace Theseus.Library.Circular
open Logic

variable {α : Type} {n a : Nat}

/-- The specification of remainder for nonnegative, representable inputs. -/
theorem remainder (t : Ty) (positive : 0 < n)
    (fits : arithmetic t (↑(a / n)) = .ok (.num ↑(a / n))) :
    integerOp t "%" a n = .ok (.num ↑(a % n)) := by
  have nz : (n : Int) ≠ 0 := by omega
  rw [Int.ofNat_tdiv] at fits
  simp only [integerOp, beq_iff_eq, nz, ite_false, fits, Int.ofNat_tmod]
  rfl

theorem remainder_int (positive : 0 < n) (bound : a ≤ 2147483647) :
    integerOp .int "%" a n = .ok (.num ↑(a % n)) := by
  apply remainder _ positive
  apply arithmetic_int
  have := Nat.div_le_self a n
  have := Nat.zero_le (a / n)
  unfold Fits
  omega

private theorem add_int {x y : Nat} (bound : x + y ≤ 2147483647) :
    integerOp .int "+" x y = .ok (.num ↑(x + y)) := by
  rw [Int.natCast_add]
  exact arithmetic_int (by unfold Fits; omega)

namespace Represents

variable {q : Buffer α} {xs : List α}

/-- The successful branch of try_push, with all arithmetic still symbolic. -/
theorem push_arithmetic (h : Represents q n xs) (limit : n ≤ 1073741824)
    (room : xs.length < n) :
    integerOp .int "+" q.head q.count = .ok (.num ↑(q.head + q.count)) ∧
    integerOp .int "%" ↑(q.head + q.count) q.capacity =
      .ok (.num (slot q.capacity q.head q.count)) ∧
    slot q.capacity q.head q.count < q.cells.length ∧
    integerOp .int "+" q.count 1 = .ok (.num ↑(q.count + 1)) := by
  have := h.head
  have := h.count
  have bound : q.head + q.count ≤ 2147483647 := by omega
  refine ⟨add_int bound, remainder_int (h.capacity.symm ▸ h.positive) bound, ?_, ?_⟩
  · rw [h.capacity, h.extent]
    exact slot_bound h.positive _ _
  · exact add_int (y := 1) (by omega)

/-- The successful branch of try_pop. The nonempty premise justifies
subtraction in the signed model and its correspondence to Nat subtraction. -/
theorem pop_arithmetic (h : Represents q n xs) (limit : n ≤ 1073741824)
    (nonempty : 0 < xs.length) :
    q.head < q.cells.length ∧
    integerOp .int "+" q.head 1 = .ok (.num ↑(q.head + 1)) ∧
    integerOp .int "%" ↑(q.head + 1) q.capacity =
      .ok (.num (slot q.capacity q.head 1)) ∧
    integerOp .int "-" q.count 1 = .ok (.num ↑(q.count - 1)) := by
  have := h.head
  have := h.count
  have := h.bound
  have bound : q.head + 1 ≤ 2147483647 := by omega
  refine ⟨by rw [h.extent]; exact h.head, add_int bound,
    remainder_int (h.capacity.symm ▸ h.positive) bound, ?_⟩
  rw [Int.natCast_sub (by omega)]
  exact arithmetic_int (by unfold Fits; omega)

end Represents
end Theseus.Library.Circular
