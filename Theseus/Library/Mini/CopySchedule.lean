import Theseus.Library.Mini.CopyStep
import Theseus.Library.Mini.CopyCredits

/-! The loop variant is the number of source elements still to be
copied. The budget schedule is checked along the same transitions as
the table and index updates. The exceptional exit owns just the prefix
that the temporary's destructor must release. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u v : State} {j n d : Nat} {b c : Budget}
  {k : Code} {vs : Stack} {start nextState : Theseus.State}

theorem Run.lead (run : Run p nextState m s q t u j b k vs) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n,c,paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,progress,entry.trans tail⟩

theorem Run.cons (run : Run p nextState mid s q t v j (Append.nextBudget b) k vs)
    (f : Frame m s q t u j b) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (change : Progress m mid s q t u v j (Append.nextBudget b) 1 0) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n+1,c,.step ok available paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,Progress.prepend f change progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,Progress.prepend f change progress,entry.trans tail⟩

theorem traverse (link : Header.Linked library p) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Run p (.live (test ++ k) vs m) m s q t u j b k vs := by
  generalize remain : q.size-u.size = n
  induction n generalizing m u b with
  | zero =>
    have done : u.size = q.size := Nat.le_antisymm f.bound (by omega)
    have guard := f.guard (p := p)
    rw [decide_eq_false (by omega : ¬u.size < q.size)] at guard
    exact ⟨m,u,0,b,.nil _,.inl ⟨done,f.initial,(guard _ _).trans (To.choose (b := false) rfl)⟩⟩
  | succ n ih =>
    have lt : u.size < q.size := by omega
    have guard := f.guard (p := p)
    rw [decide_eq_true lt] at guard
    have enter : To p (.live (test ++ k) vs m) (.live (.exec Source.copyStep :: again :: k) vs m) :=
      (guard _ _).trans (To.choose (b := true) rfl)
    obtain ⟨x,borrow⟩ : ∃ x, q.Borrow u.size x := ⟨_,List.getElem?_eq_getElem lt⟩
    have enough : m.blocks.size+8 ≤ 2^31 := by omega
    by_cases alloc : b.allocations = 0
    · exact (stop link f borrow (.allocation alloc) phase safe enough).lead enter
    by_cases copy : b.copies = 0
    · exact (stop link f borrow (.copy alloc copy) phase safe enough).lead enter
    obtain ⟨mid,change,body⟩ := step (vs := vs) link f borrow alloc copy phase (by omega)
    have rest := ih change.frame (by rw [change.effect.size,change.size];omega)
      (by rw [change.size];omega)
    exact rest.cons f alloc copy change (enter.trans body)

theorem loop (link : Header.Linked library p) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Run p (.live (.exec Source.copyLoop :: k) vs m) m s q t u j b k vs :=
  (traverse link f phase safe room).lead (Segment.one rfl rfl)

/-! The credit counters determine the first refusal, independently
of element values. Negative counters disable their respective checks.
The attempt which runs out of copy credits has already paid for storage. -/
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
