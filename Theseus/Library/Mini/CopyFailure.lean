import Theseus.Library.Mini.CopyCall

namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j d : Nat} {b c : Budget}
  {x : Item} {k : Code} {vs : Stack} {code : Int}

theorem Refused.legal (h : Refused b d code c) (ok : b.Legal) : c.Legal := by
  cases h with
  | allocation => exact ok
  | copy => exact ok.spend _

theorem refusal (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (stop : Refused b d code c)
    (run : Append.unwind p (invoke m t x k vs) m.enter t u c d code (tail k) vs) :
    Run p (.live (.exec Source.copyStep :: again :: k) vs m) m s q t u j b k vs := by
  obtain ⟨mid,thrown,change,after,paid⟩ := run
  let out : Memory := ⟨mid.blocks,m.scopes⟩
  let ex := Catch.object mid.blocks.size
  let raised := Dynamic.install mid (Dynamic.Rollback.errorBlock code)
  have full := call f borrow (by intro eq; cases eq) thrown
  have actions : raised.actions = [] := by
    simp only [raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Dynamic.install out (Dynamic.Rollback.errorBlock code) := by
    simp only [Memory.leave,raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate ex :: tail k) vs raised)
      (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
        (Dynamic.install out (Dynamic.Rollback.errorBlock code))) := by
    rw [← leave]
    exact Arguments.propagate rfl actions
  have restricted : Changes m out d u.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have after' : Ready out t u := after.leaveBlock f.original.runtime
  have plan : PlanAt out q.plan c := by rw [← f.shared]; exact paid.leaveBlock f.original.runtime
  have slot : Slot out ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress : Progress m out s q t u u j c 0 d :=
    f.advance (by rw [Nat.mul_zero,Nat.zero_add]; exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit))))
      List.take_length rfl rfl rfl (fun _ hit => .inl hit) after' plan (stop.legal f.legal)
      f.shared f.bound f.values slot
  exact ⟨out,u,0,b,.nil _,.inr ⟨borrow.within,d,code,c,stop,progress,full.trans finished⟩⟩

theorem stop (link : Header.Linked library p) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (halt : Refused b d code c)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 8 ≤ 2^31) :
    Run p (.live (.exec Source.copyStep :: again :: k) vs m) m s q t u j b k vs := by
  obtain ⟨source,_,apart⟩ := f.entry borrow
  have dispatch : Object.Ordinary (tail k) := fun m v => phase m v
  have enough : m.enter.blocks.size+3 ≤ 2^31 := by change m.blocks.size+3 ≤ _; omega
  refine refusal f borrow halt ?_
  cases halt with
  | allocation zero =>
    exact Append.denied (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs)
      link f.tmp.enter f.entered source rfl dispatch zero enough (safe _)
  | copy ok zero =>
    exact Append.failed (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs)
      link f.tmp.enter f.entered source apart rfl dispatch f.legal ok zero room (safe _)

end Theseus.Library.Mini.Copy
