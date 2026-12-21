import Theseus.Framework.ProtocolCounters

/-! Same public equations, written directly as a constructor invariant.
    This arm never inspects the candidate enumeration. -/
namespace ProtocolCheck.Compare
open Theseus Framework.Protocol.Counters Library.Concurrent
variable {O A X : Type} {c : Source O A} {d : Model O A X} {ws : Workers O A}
    {h : Log O A} {x : X}

theorem explicit (tr : Trace c d ws h x) : Equations c ws h := by
  induction tr with
  | empty =>
    constructor <;>
      simp [Source.workers,pending,waitingFor,replyingTo,remaining,Worker.due,count]
  | @call ws h x t op os _ pc todo ih =>
    obtain ⟨a,b,n,r⟩ := ih
    constructor
    · cases t <;> simp [List.countP_append,isCall,isCommit,pending,waitingFor,
        Worker.invoke,update,pc] at a ⊢ <;> omega
    · cases t <;> simp [List.countP_append,isRet,isCommit,pending,replyingTo,
        Worker.invoke,update,pc] at b ⊢ <;> omega
    · rw [remaining_call pc todo]
      simpa [List.countP_append,isCommit] using n
    · cases t <;> simpa [List.countP_append,isRet,Worker.invoke,update] using r
  | @commit ws h x t op answer z y _ pc _ ih =>
    obtain ⟨a,b,n,r⟩ := ih
    constructor
    · cases t <;> simp [List.countP_append,isCall,isCommit,pending,waitingFor,
        Worker.save,update,pc] at a ⊢ <;> omega
    · cases t <;> simp [List.countP_append,isRet,isCommit,pending,replyingTo,
        Worker.save,update,pc] at b ⊢ <;> omega
    · rw [remaining_wait pc answer z] at n
      simp [List.countP_append,isCommit]
      omega
    · cases t <;> simpa [List.countP_append,isRet,Worker.save,update] using r
  | @ret ws h x t answer _ pc ih =>
    obtain ⟨a,b,n,r⟩ := ih
    constructor
    · cases t <;> simp [List.countP_append,isCall,isCommit,pending,waitingFor,
        Worker.resume,update,pc] at a ⊢ <;> omega
    · cases t <;> simp [List.countP_append,isRet,isCommit,pending,replyingTo,
        Worker.resume,update,pc] at b ⊢ <;> omega
    · rw [remaining_ret pc]
      simpa [List.countP_append,isCommit] using n
    · cases t <;> simp [List.countP_append,isRet,Worker.resume,update] <;> omega

theorem generated (tr : Trace c d ws h x) : Equations c ws h := infer tr

#print axioms explicit
#print axioms generated
end ProtocolCheck.Compare
