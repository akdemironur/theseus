import Theseus.Library.Mini.AppendAPI

/-! Each completed copy consumes an allocation charge followed by a copy
charge. The first refusal determines the error code and the number of
private slots consumed before the exception is allocated. -/
namespace Theseus.Library.Mini.Copy

inductive Passed : Budget → Nat → Budget → Prop
  | nil (b : Budget) : Passed b 0 b
  | step {b c : Budget} {n : Nat} : b.allocations ≠ 0 → b.copies ≠ 0 →
      Passed (Append.nextBudget b) n c → Passed b (n+1) c

inductive Refused (b : Budget) : Nat → Int → Budget → Prop
  | allocation : b.allocations = 0 → Refused b 2 71 b
  | copy : b.allocations ≠ 0 → b.copies = 0 → Refused b 7 72 (b.spend .allocation)

variable {n : Nat} {b c : Budget}

theorem Passed.snoc (h : Passed b n c) (a : c.allocations ≠ 0) (x : c.copies ≠ 0) :
    Passed b (n+1) (Append.nextBudget c) := by
  induction h with
  | nil => exact .step a x (.nil _)
  | step ha hx _ ih => exact .step ha hx (ih a x)

end Theseus.Library.Mini.Copy
