import Theseus.Library.Mini.CopyCredits
import Theseus.Library.Mini.HistoryModel

/-! With just one enabled failure source, any chosen construction
index strictly below the current size can fail during a growing reserve.
Storage credits include the table. The public destruction counter
identifies the successful prefix exactly while it has room to count. -/
namespace Theseus.Library.Mini.History

inductive FailureAt (b : Budget) (i : Nat) : Int → Prop
  | allocation : b.allocations = (i : Int)+1 → b.copies < 0 → FailureAt b i 71
  | copy : b.allocations < 0 → b.copies = i → FailureAt b i 72

variable {b c paid : Budget} {i j d base : Nat} {code result n : Int}
  {q u : State} {r : Record}

theorem FailureAt.charged (atIndex : FailureAt b i code) : b.allocations ≠ 0 := by
  cases atIndex <;> omega

theorem FailureAt.balance (atIndex : FailureAt b i code)
    (bill : Copy.Passed (b.spend .allocation) j paid) :
    j ≤ i ∧ paid.destroyed = b.destroyed ∧
      (code = 71 ∧ paid.allocations = (i : Int)-j ∧ paid.copies < 0 ∨
       code = 72 ∧ paid.allocations < 0 ∧ paid.copies = (i : Int)-j) := by
  obtain ⟨a,x,count⟩ := bill.balance
  cases atIndex with
  | allocation cost disabled =>
    have pos : 0 < b.allocations := by omega
    simp only [Budget.spend,Budget.left,pos,ite_true,Budget.replace,Copy.Debited] at a x count
    omega
  | copy disabled cost =>
    simp only [Budget.disabled (c := .allocation) (b := b) disabled,Copy.Debited] at a x count
    omega

theorem FailureAt.stop (atIndex : FailureAt b i code)
    (bill : Copy.Passed (b.spend .allocation) j paid)
    (stop : Copy.Refused paid d result c) :
    j = i ∧ result = code ∧ c.destroyed = b.destroyed := by
  obtain ⟨le,count,credits⟩ := atIndex.balance bill
  cases stop with
  | allocation => omega
  | copy nz zero =>
    have neg : paid.allocations < 0 := by omega
    rw [Budget.disabled (c := .allocation) (b := paid) neg]
    omega

theorem Step.index (h : Step base (.reserve false n) q b u c r)
    (atIndex : FailureAt b i code) (position : i < q.size)
    (grow : q.cap < n) (allowed : n ≤ limit)
    (fit : b.destroyed+i ≤ 2147483647) :
    u = q ∧ c.destroyed = b.destroyed+i ∧ ∃ partialState : State,
      partialState.size = i ∧ partialState.contents = q.contents.take i ∧
      r = fail code ((copyTemp base).entry :: releases partialState.items) ∧ r.events.Nodup := by
  cases h with
  | small | excessive => omega
  | table _ zero => exact (atIndex.charged zero).elim
  | copied mode _ bill len _ _ =>
    cases mode
    have := (atIndex.balance bill).1
    simp only [Grow.count,Option.toList_none,List.length_nil] at len
    omega
  | @copyFail _ _ _ _ _ v _ _ _ last mode _ unique _ values bill stop =>
    obtain ⟨whereAt,rfl,count⟩ := atIndex.stop bill stop
    rw [whereAt] at values
    refine ⟨rfl,?_,v,whereAt,values,rfl,unique⟩
    have length : v.items.length = i := whereAt
    rw [Caller.destruction_bill last v.items (by omega)]
    simp [count,length]

end Theseus.Library.Mini.History
