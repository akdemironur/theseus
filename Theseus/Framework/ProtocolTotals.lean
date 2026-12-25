import Theseus.Framework.ProtocolCharge

/-! Recover the complete script price independently of the interleaving.
    Only the commit removes a waiting operation from the unpaid suffix. -/
namespace Theseus.Framework.Protocol
open Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {h : Log O A} {x : X} {rate : O → Nat}

def unpaid (rate : O → Nat) (w : Worker O A) :=
  (w.todo.map rate).sum + match w.pc with
    | .wait op => rate op
    | _ => 0

def outstanding (rate : O → Nat) (ws : Workers O A) :=
  unpaid rate (ws false) + unpaid rate (ws true)

private theorem pair (rate : O → Nat) (ws : Workers O A) (t : Bool) :
    outstanding rate ws = unpaid rate (ws t) + unpaid rate (ws (!t)) := by
  cases t
  · rfl
  · exact Nat.add_comm ..

theorem balance (rate : O → Nat) (trace : Trace c d ws h x) :
    bill c d rate h + outstanding rate ws = outstanding rate c.workers := by
  induction trace with
  | empty => exact Nat.zero_add _
  | @call ws h x t op os tr idle todo ih =>
    rw [bill_cons tr,pair _ _ t,update_self,update_other _ _ (by cases t <;> decide)]
    rw [pair _ ws t] at ih
    simp [unpaid,Worker.invoke,todo,idle,debit] at ih ⊢
    omega
  | @commit ws h x t op a z y tr wait effect ih =>
    rw [bill_commit tr wait,pair _ _ t,update_self,update_other _ _ (by cases t <;> decide)]
    rw [pair _ ws t] at ih
    simp [unpaid,Worker.save,wait] at ih ⊢
    omega
  | @ret ws h x t a tr ready ih =>
    rw [bill_cons tr,pair _ _ t,update_self,update_other _ _ (by cases t <;> decide)]
    rw [pair _ ws t] at ih
    simpa [unpaid,Worker.resume,ready,debit] using ih

theorem total (rate : O → Nat) (trace : Trace c d ws h x) (done : ∀ t, (ws t).complete) :
    bill c d rate h = (c.scripts false |>.map rate).sum + (c.scripts true |>.map rate).sum ∧
    h.countP Counters.isCommit = Counters.count c ∧
    h.countP Counters.isCall = h.countP Counters.isCommit ∧
    h.countP Counters.isRet = h.countP Counters.isCommit := by
  have paid := balance rate trace
  obtain ⟨calls,commits,n,_⟩ := Counters.infer trace
  simp only [remaining,Worker.due,Counters.pending,Counters.waitingFor,Counters.replyingTo,
    outstanding,unpaid,(done false).1,(done false).2,(done true).1,(done true).2,
    Source.workers] at paid calls commits n
  simpa using And.intro paid (And.intro n (And.intro calls commits.symm))

end Theseus.Framework.Protocol
