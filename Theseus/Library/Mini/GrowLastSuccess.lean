import Theseus.Library.Mini.GrowLast

/-! Success of the optional final append extends the temporary by one
fresh object and leaves the already completed source traversal unchanged. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

structure Pending (g : Growth) (mid : Memory) (v : State) (b : Budget) (i : Nat) : Prop where
  frontier : Frontier g mid v 0
  tmp : Ready mid g.f.site v
  plan : PlanAt mid g.r b
  legal : b.Legal
  slot : Slot mid ⟨idx g,0⟩ (Copy.index i) 0 .int .live (.num i)

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State} {g : Growth}
  {n : Nat} {b paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {last : Addr} {start : Theseus.State}

theorem Frontier.pushed (a : Frontier g mid v 0)
    (step : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns) :
    Frontier g out (v.push (Append.nextItem mid x)) 0 := by
  have low := a.lower
  have new (j : Nat) (hit : (Append.nextItem mid x).owns j) : mid.blocks.size ≤ j := by
    simp only [Append.nextItem,Item.owns] at hit
    omega
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,a.size,State.push_size]; omega,
    a.shared,a.cap,a.table,?_,?_,?_,?_⟩
  · exact fun j lt no => (step.same j (by omega) (a.away lt no)).trans (a.old j lt no)
  · intro j hit
    rcases State.owns_push.mp hit with old|append
    · exact a.fresh j old
    · have := new _ append
      omega
  · intro hit
    rcases State.touches_push.mp hit with old|append
    · exact a.outside old
    · have := new _ append
      unfold idx at this
      omega
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne (fun hit => free (State.owns_push.mpr (.inl hit))))
  · exact step.holes j ge hi (fun hit => free (State.owns_push.mpr (.inr hit)))

theorem last_success (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
    (guarded : m.blocks[0]? = some none) (input : Append.Input Tracked.Members m s q x)
    (ok : paid.allocations ≠ 0) (available : paid.copies ≠ 0)
    (eq : v.size = q.size) (space : q.size+1 ≤ n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    ∃ out, To p (.live (tail k) vs mid) (.live (commitCode k) vs out) ∧
      Pending (temp m s q n x.loc) out (v.push (Append.nextItem mid x))
        (Append.nextBudget paid) q.size := by
  let g := temp m s q n x.loc
  have size := a.size
  rw [temp_size] at size
  have enough : mid.enter.blocks.size+7 ≤ 2^31 := by change mid.blocks.size+7 ≤ _; omega
  have phase : Object.Ordinary (lastCode k) := fun _ _ => ordinary _ _
  obtain ⟨source,fits,apart⟩ := a.entry h input f.original.runtime
  have spare : v.size < v.cap := by rw [eq,a.cap]; exact space
  obtain ⟨next,run,step,now,charge⟩ := Append.success (i := Source.info "72:26" .void)
    (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs) (vs := vs)
    link f.tmp.enter f.entered source apart rfl phase f.legal ok available spare fits enough
  let out : Memory := ⟨next.blocks,mid.scopes⟩
  have evals := a.call h f guarded source (by intro h; cases h) run
  have actions : next.actions = [] := by
    simp only [Memory.actions,step.scopes,Memory.enter]
    rfl
  have leave : next.leave = out := by
    simp only [Memory.leave,step.scopes,Memory.enter]
    rfl
  have effect : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns :=
    ⟨rfl,step.size,step.dead,step.same,step.holes⟩
  refine ⟨out,evals.trans ?_,a.pushed effect,now.leaveBlock f.original.runtime,?_,
    (f.legal.spend _).spend _,?_⟩
  · refine To.step (u := .live (.leave :: commitCode k) vs next) rfl rfl ?_
    rw [← leave]
    exact To.leave actions
  · rw [← a.shared]; exact charge.leaveBlock f.original.runtime
  · rw [← eq]
    exact f.slot.transport (effect.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      f.disjoint) f.original.runtime

end Theseus.Library.Mini.Grow
