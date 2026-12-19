import Theseus.Library.Mini.GrowLast

/-! A refused final append happens after the whole source was copied.
The original is still owned. Unwind the inner block first and then
reuse exactly the prefix destructor and caller rollback proof. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State} {g : Growth}
  {n d : Nat} {b c paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {code : Int} {start : Theseus.State}

theorem Frontier.refused (a : Frontier g mid v 0) (step : Changes mid out d v.plan.owns) :
    Frontier g out v d := by
  have sz := a.size
  have low := a.lower
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,sz,Nat.add_zero],a.shared,a.cap,a.table,
    ?_,a.fresh,a.outside,?_⟩
  · exact fun j lt no => (step.same j (by omega) (fun hit => no (a.shared ▸ hit))).trans
      (a.old j lt no)
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne free)
  · exact step.retired j ge hi

theorem last_failed (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
    (guarded : m.blocks[0]? = some none) (input : Append.Input Tracked.Members m s q x)
    (steps : Copy.Passed (b.spend .allocation) v.size paid)
    (stop : Copy.Refused paid d code c) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) (toLast : To p start (.live (tail k) vs mid)) :
    Failure p start m s q b k vs (q.size+1) := by
  let g := temp m s q n x.loc
  have size := a.size
  rw [temp_size] at size
  have bound := f.bound
  have enough : mid.enter.blocks.size+8 ≤ 2^31 := by change mid.blocks.size+8 ≤ _; omega
  have phase : Object.Ordinary (lastCode k) := fun _ _ => ordinary _ _
  obtain ⟨source,_,apart⟩ := a.entry h input f.original.runtime
  have abort : Append.unwind p (lastInvoke mid g.f.site x k vs) mid.enter g.f.site v c d code
      (lastCode k) vs := by
    cases stop with
    | allocation zero =>
      exact Append.denied (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered source rfl phase zero (by omega) (safe _)
    | copy ok zero =>
      exact Append.failed (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered source apart rfl phase f.legal ok zero enough (safe _)
  obtain ⟨endMem,throwing,change,after,budget⟩ := abort
  let out : Memory := ⟨endMem.blocks,mid.scopes⟩
  let ex := Catch.object endMem.blocks.size
  let raised := Copy.raised endMem code
  have evals := a.call h f guarded source (by intro eq; cases eq) throwing
  have actions : raised.actions = [] := by
    simp only [raised,Copy.raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Copy.raised out code := by
    simp only [Memory.leave,raised,Copy.raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate ex :: lastCode k) vs raised)
      (.live (.propagate (Catch.object out.blocks.size) :: commitCode k) vs
        (Copy.raised out code)) := by
    rw [← leave]
    exact Arguments.propagate rfl actions
  have restricted : Changes mid out d v.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have post : PlanAt out q.plan c := by rw [← f.shared]; exact budget.leaveBlock f.original.runtime
  have effect : Added mid out (7*0+d) (Copy.writes g.f.site v (idx g)) (inside v.items) := by
    rw [Nat.mul_zero,Nat.zero_add]
    exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit)))
  have slot : Slot out ⟨idx g,0⟩ (Copy.index v.size) 0 .int .live (.num v.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress := f.advance effect List.take_length rfl rfl rfl (fun _ hit => .inl hit)
    (after.leaveBlock f.original.runtime) post (stop.legal f.legal) f.shared f.bound f.values slot
  exact fail link h (a.refused restricted) progress.frame steps stop (by omega) room rfl
    ((toLast.trans evals).trans finished)

end Theseus.Library.Mini.Grow
