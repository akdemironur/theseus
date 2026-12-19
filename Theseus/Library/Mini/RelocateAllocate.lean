import Theseus.Library.Mini.RelocateFrontier

/-! Symbolic preallocation. The variant is the number of missing
destinations. Exhausting the budget can only stop at the next check,
before the original sequence has been touched. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s : Site} {q u : State} {b : Budget}
  {n : Nat} {k : Code} {vs : Stack}

theorem Frontier.extend (a : Frontier m mid s q u n b) (lt : u.size < q.size)
    (ok : (pay b (u.size+1)).allocations ≠ 0)
    (change : Added mid out 6 (u.touches (site m)) (zero mid).owns)
    (tmp : Ready out (site m) (u.push (zero mid)))
    (plan : PlanAt out q.plan ((pay b (u.size+1)).spend .allocation)) :
    Frontier m out s q (u.push (zero mid)) n b := by
  have paid := (next_iff a.paid).mp ok
  have capacity := a.size
  have cost : Added (strip m mid) (strip m out) 6 (u.touches (site m)) (zero mid).owns :=
    ⟨rfl,change.size,change.dead,change.same,change.holes⟩
  have step := a.effect.trans (L := (u.push (zero mid)).owns (site m)) cost
    (by
      rintro j before (own|pl)
      · exact False.elim (Nat.not_lt_of_ge (a.fresh j own) before)
      exact a.shared ▸ pl)
    (fun _ own => State.owns_push.mpr (.inl own))
    (fun _ own => State.owns_push.mpr (.inr own))
  refine ⟨a.base,change.scopes.trans a.scope,?_,?_,tmp,?_,?_,?_,a.shared,a.space,a.cap,?_,?_⟩
  · rw [State.push_size,show 9+6*(u.size+1) = 9+6*u.size+6 by omega]
    exact step
  · intro j own
    rcases State.owns_push.mp own with old|new
    · exact a.fresh _ old
    simp only [zero,Item.owns] at new
    omega
  · rw [State.push_size,← pay_next paid]
    exact plan
  · rw [State.push_size,← pay_next paid]
    exact a.legal.spend _
  · rw [State.push_size]; exact paid
  · rw [State.push_size]; exact lt
  · rw [State.push_size,List.replicate_succ',← a.contents]
    simp [State.push,State.contents,values,zero]

def Preallocated (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ mid u, Frontier m mid s q u n b ∧
    ((u.size = q.size ∧ Enough b q.size ∧ To p start (.live k vs mid)) ∨
    (u.size < q.size ∧ ¬Enough b q.size ∧ u.size = b.allocations.toNat-1 ∧
      To p start (.live (.propagate (Catch.object (mid.blocks.size+1)) :: allocAgain :: k)
        vs (error mid))))

theorem Preallocated.lead {start nextState : Theseus.State}
    (run : Preallocated p nextState m s q n b k vs) (enter : To p start nextState) :
    Preallocated p start m s q n b k vs := by
  obtain ⟨endMem,v,a,final⟩ := run
  refine ⟨endMem,v,a,?_⟩
  rcases final with ⟨len,paid,run⟩|⟨lt,no,len,run⟩
  · exact .inl ⟨len,paid,enter.trans run⟩
  exact .inr ⟨lt,no,len,enter.trans run⟩

theorem allocate (link : Header.Linked library p) (a : Frontier m mid s q u n b)
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9+6*q.size ≤ 2^31) :
    Preallocated p (.live (allocTest ++ k) vs mid) m s q n b k vs := by
  generalize remain : q.size-u.size = d
  induction d generalizing u mid with
  | zero =>
    have done : u.size = q.size := Nat.le_antisymm a.bound (by omega)
    have check := a.pair.guard (p := p)
    rw [decide_eq_false (by omega : ¬u.size < q.size)] at check
    exact ⟨mid,u,a,.inl ⟨done,done ▸ a.paid,(check _ _).trans (To.choose (b := false) rfl)⟩⟩
  | succ d ih =>
    have lt : u.size < q.size := by omega
    have check := a.pair.guard (p := p)
    rw [decide_eq_true lt] at check
    have enter : To p (.live (allocTest ++ k) vs mid)
        (.live (.exec allocateBody :: allocAgain :: k) vs mid) :=
      (check _ _).trans (To.choose (b := true) rfl)
    have cap := a.size
    by_cases halt : (pay b (u.size+1)).allocations = 0
    · have last := a.paid
      have no : ¬Enough b (u.size+1) := fun more => (next_iff last).mpr more halt
      have endAt : b.allocations = ↑u.size+1 := by unfold Enough at *; omega
      exact ⟨mid,u,a,.inr ⟨lt,by unfold Enough;omega,by omega,
        enter.trans (a.pair.stop link halt ordinary safe (by omega))⟩⟩
    obtain ⟨after,run,step,tmp,plan⟩ := allocate_one (vs := vs) link a.pair lt halt ordinary (by omega)
    exact (ih (a.extend lt halt step tmp plan) (by rw [State.push_size];omega)).lead (enter.trans run)

end Theseus.Library.Mini.Relocate
