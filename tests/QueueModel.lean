import Theseus.Library.QueueArithmetic

/-! Kernel checks of the mathematical interface and its representation.
These are independent of the imported-program proof obligations. -/

open Theseus Theseus.Library Theseus.Library.Circular

private def one : Buffer Int := Buffer.borrow [7] 1

example : Represents one 1 [] := Represents.borrow rfl (by decide)

-- Full retry and empty retry preserve the entire representation and the
-- actual output cell. In particular, rejection does not overwrite the entry.
private def oneOps : List (Fifo.Request Int) :=
  [.pop 123, .push 10, .push 20, .size, .pop 123, .pop 10, .push 30]

example : history Buffer.step one oneOps =
    ([.popped false 123, .pushed true, .pushed false, .size 1,
      .popped true 10, .popped false 10, .pushed true], ⟨[30], 1, 0, 1⟩) := by decide

example : (history Buffer.step one [.push 10, .push 20, .pop 0]).1 ≠
    [.pushed true, .pushed true, .popped true 20] := by decide

example : (one.step (.pop 123)).1 ≠ .popped false 0 := by decide

-- Crossing the last slot writes slot zero and keeps another unused slot.
example : Represents (⟨[8, 9, 10], 3, 2, 1⟩ : Buffer Int) 3 [10] := by
  apply Represents.mk <;> decide

example : (⟨[8, 9, 10], 3, 2, 1⟩ : Buffer Int).step (.push 20) =
    (.pushed true, ⟨[20, 9, 10], 3, 2, 2⟩) := by decide

-- The bound covers the pre-remainder addition. Raising the capacity by
-- one permits head and count of 2^30 on a non-full queue. Model only.
example : integerOp .int "+" 1073741823 1073741823 = .ok (.num 2147483646) := rfl

example : integerOp .int "+" 1073741824 1073741824 =
    .error (.ub "signed integer overflow") := rfl
