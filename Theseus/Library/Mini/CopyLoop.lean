import Theseus.Library.Mini.CopyStep

/-! The loop variant is the number of source elements still to be
copied. The budget schedule is checked along the same transitions as
the table and index updates. The exceptional exit owns just the prefix
that the temporary's destructor must release. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u v : State} {j : Nat} {b : Budget}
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

end Theseus.Library.Mini.Copy
