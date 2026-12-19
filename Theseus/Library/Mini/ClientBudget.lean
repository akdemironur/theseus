import Theseus.Library.Mini.ClientPair

/-! Count exactly the successful prefix of each failed call. The
allocation counter includes the table, while the caller observes only
destructions of constructed Tracked objects. -/
namespace Theseus.Library.Mini.Caller
open Logic

def Input.beforeCopy (a : Input) : Budget := ⟨-1,a.copies,1⟩
def Input.copied (a : Input) : Budget := ⟨-1,0,a.afterCopy⟩
def Input.beforeMove (a : Input) : Budget := ⟨(a.placeholders+1 : Nat),-1,a.afterCopy⟩
def Input.moved (a : Input) : Budget := ⟨0,-1,a.afterMove⟩

variable {g : File} {a : Input} {r : Grow.Refusal} {q : State} {b : Budget}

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

theorem partialBill {i n : Nat} (bill : Copy.Passed ⟨-1,n,1⟩ i b) :
    b = ⟨-1,(n : Int)-i,1⟩ ∧ i ≤ n := by
  induction i generalizing n with
  | zero => cases bill; simp
  | succ i ih =>
    cases bill with
    | step _ left next =>
      have pos : 0 < n := by change (n : Int) ≠ 0 at left; omega
      have pay : Append.nextBudget ⟨-1,n,1⟩ = ⟨-1,(n-1 : Nat),1⟩ := by
        simp [Append.nextBudget,Budget.spend,Budget.replace,Budget.left,pos]; omega
      rw [pay] at next
      obtain ⟨eq,le⟩ := ih next
      rw [eq]
      simp only [Budget.mk.injEq]
      exact ⟨⟨trivial, by omega, trivial⟩, by omega⟩

theorem copyBill (ok : Valid g a)
    (bill : Copy.Passed (a.beforeCopy.spend .allocation) r.partialState.size r.paid)
    (refusal : Copy.Refused r.paid r.cost r.code r.final) :
    r.partialState.size = a.copies ∧ r.cost = 7 ∧ r.code = 72 ∧ r.budget = a.copied := by
  have raw : Copy.Passed ⟨-1,a.copies,1⟩ r.partialState.size r.paid := bill
  obtain ⟨eq,le⟩ := partialBill raw
  rw [eq] at refusal
  rcases r with ⟨partialState,paid,final,cost,code⟩
  simp only at *
  cases refusal with
  | allocation bad => contradiction
  | copy _ zero =>
    simp only at zero
    have size : partialState.size = a.copies := by omega
    have fit := ok.prefixSize
    refine ⟨size,rfl,rfl,?_⟩
    simp only [Grow.Refusal.budget,size,Int.sub_self]
    change counted ⟨-1,0,1⟩ partialState.items = _
    unfold State.size at size
    rw [destruction_bill _ _ (by simp only; omega),size]
    rfl

theorem moveBill (ok : Valid g a) (size : q.size = a.beforeMove.allocations.toNat-1) :
    q.size = a.placeholders ∧
    counted (Relocate.pay a.beforeMove (q.size+1)) q.items = a.moved := by
  simp [Input.beforeMove] at size
  have fit := ok.prefixSize
  have pay : Relocate.pay a.beforeMove (q.size+1) = ⟨0,-1,a.afterCopy⟩ := by
    simp [Relocate.pay,Input.beforeMove,size]; omega
  refine ⟨size,?_⟩
  rw [pay]
  unfold State.size at size
  rw [destruction_bill _ _ (by simp only [Input.afterCopy]; omega),size]
  rfl

end Theseus.Library.Mini.Caller
