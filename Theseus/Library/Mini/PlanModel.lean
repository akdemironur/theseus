import Theseus.Library.Mini.Site

/-! The failure plan is external to the vector. An attempted charge
either leaves a negative budget alone, consumes one positive credit,
or throws at zero. Destructor counts remain representable. -/
namespace Theseus.Library.Mini
open Logic

structure Budget where
  allocations : Int
  copies : Int
  destroyed : Int
  deriving DecidableEq, Repr

inductive Charge where
  | allocation
  | copy
  deriving DecidableEq, Repr

def Charge.name : Charge → String
  | .allocation => allocationName
  | .copy => copyName

def Charge.code : Charge → Int
  | .allocation => 71
  | .copy => 72

def Charge.address (c : Charge) (q : Plan) : Addr :=
  ⟨q.root + (match c with | .allocation => 1 | .copy => 2),0⟩

namespace Budget

def initial : Budget := ⟨-1,-1,0⟩

def Legal (b : Budget) := Fits b.allocations ∧ Fits b.copies ∧ Fits b.destroyed

def left (b : Budget) : Charge → Int
  | .allocation => b.allocations
  | .copy => b.copies

def replace (b : Budget) (c : Charge) (z : Int) : Budget :=
  match c with
  | .allocation => {b with allocations := z}
  | .copy => {b with copies := z}

def spend (b : Budget) (c : Charge) :=
  if 0 < b.left c then b.replace c (b.left c - 1) else b

def record (b : Budget) :=
  if b.destroyed < 2147483647 then {b with destroyed := b.destroyed + 1} else b

variable {b : Budget} {c : Charge} {n : Nat}

theorem initial_legal : initial.Legal := by unfold initial Legal Fits; decide

theorem Legal.left_fits (ok : b.Legal) (c : Charge) : Fits (b.left c) := by
  cases c
  · exact ok.1
  · exact ok.2.1

theorem Legal.spend (ok : b.Legal) (c : Charge) : (b.spend c).Legal := by
  unfold Budget.spend
  split
  · cases c <;> simp only [Legal,Fits,replace,left] at * <;> omega
  · exact ok

theorem Legal.record (ok : b.Legal) : b.record.Legal := by
  unfold Budget.record
  split
  · simp only [Legal,Fits] at *
    omega
  · exact ok

theorem disabled (h : b.left c < 0) : b.spend c = b := ite_eq_right (by omega)

theorem remaining (h : 0 < b.left c) : (b.spend c).left c = b.left c - 1 := by
  rw [spend,ite_eq_left h]
  cases c <;> rfl

theorem untouched (b : Budget) : (b.spend .allocation).copies = b.copies ∧
    (b.spend .copy).allocations = b.allocations ∧ (b.spend c).destroyed = b.destroyed := by
  cases c <;> simp only [spend] <;> split <;> split <;> exact ⟨rfl,rfl,rfl⟩

/-- Exactly the first n attempts succeed under a nonnegative budget n. -/
inductive Successes (c : Charge) : Budget → Nat → Budget → Prop where
  | nil (b : Budget) : Successes c b 0 b
  | step {b out : Budget} {n : Nat} : b.left c ≠ 0 → Successes c (b.spend c) n out →
      Successes c b (n+1) out

theorem until_failure (h : b.left c = n) :
    ∃ out, Successes c b n out ∧ out.left c = 0 := by
  induction n generalizing b with
  | zero => exact ⟨_,.nil _,h⟩
  | succ n ih =>
    have pos : 0 < b.left c := by omega
    obtain ⟨out,ok,none⟩ := ih (b := b.spend c) (by rw [remaining pos,h]; omega)
    exact ⟨out,.step (by omega) ok,none⟩

theorem disabled_success (h : b.left c < 0) (n : Nat) : Successes c b n b := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .step (by omega) (by rw [disabled h]; exact ih)

theorem no_extra {out : Budget} (h : Successes c b n out) (finite : 0 ≤ b.left c) :
    out.left c = b.left c - n ∧ 0 ≤ out.left c := by
  induction h with
  | nil => simp [finite]
  | @step b out n ok tail ih =>
    have pos : 0 < b.left c := by omega
    have step := remaining pos
    obtain ⟨eq,valid⟩ := ih (by omega)
    exact ⟨by omega,valid⟩

end Budget
end Theseus.Library.Mini
