import Theseus.Library.Mini.CopyLoop

/-! The credit counters determine the first refusal, independently
of element values. Negative counters disable their respective checks.
The attempt which runs out of copy credits has already paid for storage. -/
namespace Theseus.Library.Mini.Copy
open Logic

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j n d : Nat} {b c : Budget}
  {k : Code} {vs : Stack}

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

variable (link : Header.Linked library p) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31)
include link f phase safe room

theorem copy_failure (alloc : b.allocations < 0) (budget : b.copies = n)
    (strict : u.size+n < q.size) :
    ∃ out v, Progress m out s q t u v j ⟨b.allocations,0,b.destroyed⟩ n 7 ∧
      To p (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock 72))) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,hd⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,_⟩ | ⟨_,d,code,c,stop,progress,run⟩
  · have := progress.size
    omega
  cases stop with
  | allocation => omega
  | copy _ zero =>
    have hit : count = n := by omega
    have same : paid.spend .allocation = ⟨b.allocations,0,b.destroyed⟩ := by
      rw [Budget.disabled (by change paid.allocations < 0; omega)]
      cases paid
      simp only [Budget.mk.injEq] at *
      omega
    rw [hit,same] at progress
    exact ⟨out,v,progress,run⟩

theorem allocation_failure (budget : b.allocations = n) (copies : b.copies < 0)
    (strict : u.size+n < q.size) :
    ∃ out v, Progress m out s q t u v j ⟨0,b.copies,b.destroyed⟩ n 2 ∧
      To p (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock 71))) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,hd⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,_⟩ | ⟨_,d,code,c,stop,progress,run⟩
  · have := progress.size
    omega
  cases stop with
  | copy => omega
  | allocation zero =>
    have hit : count = n := by omega
    have same : paid = ⟨0,b.copies,b.destroyed⟩ := by
      cases paid
      simp only [Budget.mk.injEq] at *
      omega
    rw [hit,same] at progress
    exact ⟨out,v,progress,run⟩

theorem complete (a : b.allocations < 0 ∨ q.size-u.size ≤ b.allocations)
    (x : b.copies < 0 ∨ q.size-u.size ≤ b.copies) :
    ∃ out v c, Passed b (q.size-u.size) c ∧ Progress m out s q t u v j c (q.size-u.size) 0 ∧
      v.contents = q.contents ∧ To p (.live (.exec Source.copyLoop :: k) vs m) (.live k vs out) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,_⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,run⟩ | ⟨lt,d,code,c,stop,progress,_⟩
  · have size := progress.size
    have hit : count = q.size-u.size := by omega
    rw [hit] at steps progress
    refine ⟨out,v,paid,steps,progress,?_,run⟩
    rw [progress.frame.values,done,show q.size = q.contents.length by
      simp [State.size,State.contents,values],List.take_length]
  · have size := progress.size
    cases stop <;> omega

end Theseus.Library.Mini.Copy
