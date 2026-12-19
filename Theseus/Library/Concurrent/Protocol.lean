import Theseus.Library.Concurrent.Contract

/-! Facts about arbitrary prefixes of both scripts. The charge for a call
stays reserved through waiting and all its ordinary steps. It is deducted
exactly when its result becomes observable at release. -/
namespace Theseus.Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {op : O} {os : List O} {a : A} {z : Int}
  {t : Bool} {x : X} {h : Log O A}

def Worker.legal (d : Model O A X) (w : Worker O A) :=
  (∀ op, op ∈ w.todo → d.eligible op) ∧ ∀ op, w.pc = .wait op → d.eligible op

theorem Trace.legal (tr : Trace c d ws h x) (ok : ∀ t op, op ∈ c.scripts t → d.eligible op) :
    ∀ t, (ws t).legal d := by
  induction tr with
  | empty => exact fun t => ⟨ok t,fun _ he => by cases he⟩
  | @call ws h x t op os _ _ todo ih =>
    intro u
    by_cases eq : u = t
    · subst u
      rw [update_self]
      constructor
      · intro o mem
        exact (ih t).1 _ (List.mem_of_mem_tail mem)
      · intro o wait
        cases wait
        exact (ih t).1 _ (by rw [todo]; exact List.mem_cons_self)
    · rw [update_other _ _ eq]; exact ih u
  | @commit ws h x t op a z y _ _ _ ih =>
    intro u
    by_cases eq : u = t
    · subst u; rw [update_self]; exact ⟨(ih t).1,fun _ he => by cases he⟩
    · rw [update_other _ _ eq]; exact ih u
  | @ret ws h x t a _ _ ih =>
    intro u
    by_cases eq : u = t
    · subst u; rw [update_self]; exact ⟨(ih t).1,fun _ he => by cases he⟩
    · rw [update_other _ _ eq]; exact ih u

theorem remaining_pair (ws : Workers O A) (t : Bool) :
    remaining ws = (ws t).due + (ws (!t)).due := by
  cases t
  · rfl
  · exact Nat.add_comm ..

theorem remaining_update (w : Worker O A) :
    remaining (update ws t w) = w.due + (ws (!t)).due := by
  rw [remaining_pair _ t,update_self,update_other _ _ (by cases t <;> decide)]

theorem remaining_call (pc : (ws t).pc = .idle) (todo : (ws t).todo = op :: os) :
    remaining (update ws t ((ws t).invoke op)) = remaining ws := by
  rw [remaining_update,remaining_pair ws t]
  simp [Worker.due,Worker.invoke,pc,todo]

theorem remaining_ret (pc : (ws t).pc = .reply a) :
    remaining (update ws t (ws t).resume) = remaining ws := by
  rw [remaining_update,remaining_pair ws t]
  simp [Worker.due,Worker.resume,pc]

theorem remaining_wait (pc : (ws t).pc = .wait op) (a : A) (z : Int) :
    remaining ws = remaining (update ws t ((ws t).save a z)) + 1 := by
  rw [remaining_update,remaining_pair ws t]
  simp only [Worker.due,Worker.save,pc]; omega

theorem Model.room.charge {m out : Memory} {n : Nat}
    (h : d.room (n+1) m) (used : out.blocks.size ≤ m.blocks.size + d.cost) :
    d.room n out := by
  unfold Model.room at *
  rw [Nat.mul_succ] at h
  omega

theorem Model.room.enter {m : Memory} {n : Nat} (h : d.room (n+1) m) :
    m.blocks.size + d.cost ≤ 2^31 := by
  unfold Model.room at h
  rw [Nat.mul_succ] at h
  omega

end Theseus.Library.Concurrent
