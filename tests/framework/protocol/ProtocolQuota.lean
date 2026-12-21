import Theseus.Framework.ProtocolSchedule

/-! A quota counts public call, commit and return events. It makes no claim
about machine ticks, device progress or realizability of an interleaving. -/
namespace Theseus.Framework.Protocol.Schedule
open Library.Concurrent

variable {O A X : Type} {d : Model O A X} {s u : Boundary O A X}
    {ts : List Bool} {e : Event O A} {t : Bool}

def eventsLeft (w : Worker O A) : Nat :=
  3 * w.todo.length + match w.pc with
    | .idle => 0
    | .wait _ => 2
    | .reply _ => 1

theorem complete_iff_zero (w : Worker O A) : w.complete ↔ eventsLeft w = 0 := by
  cases pc : w.pc <;> cases todo : w.todo <;>
    simp [Worker.complete,eventsLeft,pc,todo] <;> omega

theorem emit_none_iff (d : Model O A X) (s : Boundary O A X) (t : Bool) :
    emit d s t = none ↔ eventsLeft (s.workers t) = 0 := by
  rw [← complete_iff_zero]
  cases pc : (s.workers t).pc <;> cases todo : (s.workers t).todo <;>
    simp [Worker.complete,emit,pc,todo]

/-- The selected worker spends exactly one event. The other worker keeps
its full quota, even when the current abstract state changes. -/
theorem advance_quota (ok : Allows d s e) (b : Bool) :
    eventsLeft (s.workers b) = eventsLeft ((advance d s e).workers b) +
      (if b = actor e then 1 else 0) := by
  cases ok with
  | @call t op rest idle todo =>
    cases b <;> cases t <;>
      simp [actor,advance,eventsLeft,update,Worker.invoke,idle,todo] <;> omega
  | @commit t op a z y waiting effect =>
    cases b <;> cases t <;>
      simp [actor,advance,eventsLeft,update,Worker.save,waiting] <;> omega
  | @ret t a ready =>
    cases b <;> cases t <;>
      simp [actor,advance,eventsLeft,update,Worker.resume,ready] <;> omega

private theorem tick (key : emit d s t = some e) (b : Bool) :
    eventsLeft (s.workers b) = eventsLeft ((advance d s e).workers b) +
      (if b = t then 1 else 0) := by
  obtain ⟨ok,id⟩ := allowed key
  rw [← id]
  exact advance_quota ok b

theorem conserve (hit : decode d s ts = some u) (b : Bool) :
    eventsLeft (s.workers b) = ts.count b + eventsLeft (u.workers b) := by
  induction ts generalizing s with
  | nil =>
    obtain rfl := Option.some.inj hit
    simp
  | cons t ts ih =>
    rw [decode] at hit
    cases key : emit d s t with
    | none => simp [key] at hit
    | some e =>
      rw [key] at hit
      have rest := ih (s := advance d s e) hit
      have step := tick key b
      cases b <;> cases t <;> simp at step ⊢ <;> omega

private theorem fits (d : Model O A X) (s : Boundary O A X) (ts : List Bool)
    (le : ∀ b, ts.count b ≤ eventsLeft (s.workers b)) : decode d s ts ≠ none := by
  induction ts generalizing s with
  | nil => simp [decode]
  | cons t ts ih =>
    rw [decode]
    cases key : emit d s t with
    | none =>
      have zero := (emit_none_iff d s t).mp key
      have need := le t
      cases t <;> simp at need <;> omega
    | some e =>
      apply ih (s := advance d s e)
      intro b
      have budget := le b
      have step := tick key b
      cases b <;> cases t <;> simp at budget step <;> omega

theorem decode_iff (d : Model O A X) (s : Boundary O A X) (ts : List Bool) :
    decode d s ts ≠ none ↔
      ts.count false ≤ eventsLeft (s.workers false) ∧
      ts.count true ≤ eventsLeft (s.workers true) := by
  constructor
  · intro ne
    cases hit : decode d s ts with
    | none => exact (ne hit).elim
    | some u =>
      have bound (b : Bool) : ts.count b ≤ eventsLeft (s.workers b) := by
        rw [conserve hit b]
        exact Nat.le_add_right _ _
      exact ⟨bound false,bound true⟩
  · rintro ⟨left,right⟩
    apply fits
    intro b
    cases b
    · exact left
    · exact right

theorem complete_one (hit : decode d s ts = some u) (b : Bool) :
    (u.workers b).complete ↔ ts.count b = eventsLeft (s.workers b) := by
  rw [complete_iff_zero,conserve hit b]
  omega

theorem complete_iff (hit : decode d s ts = some u) :
    (∀ b, (u.workers b).complete) ↔
      ts.count false = eventsLeft (s.workers false) ∧
      ts.count true = eventsLeft (s.workers true) := by
  constructor
  · intro done
    exact ⟨(complete_one hit false).mp (done false),(complete_one hit true).mp (done true)⟩
  · rintro ⟨left,right⟩ b
    apply (complete_one hit b).mpr
    cases b
    · exact left
    · exact right

/-- At launch the exact quotas characterize projections of complete logs
in the abstract protocol. Every payload is supplied by the existing decoder. -/
theorem launch_complete_iff (c : Source O A) (d : Model O A X) (ts : List Bool) :
    (∃ h, Library.Concurrent.Complete c d h ∧ h.map actor = ts) ↔
      ts.count false = 3 * (c.scripts false).length ∧
      ts.count true = 3 * (c.scripts true).length := by
  have initial (b : Bool) :
      eventsLeft ((start c d).workers b) = 3 * (c.scripts b).length := rfl
  rw [← initial false,← initial true]
  constructor
  · rintro ⟨h,⟨ws,x,tr,done⟩,rfl⟩
    apply (complete_iff (roundTrip tr)).mp
    rw [(agree tr).workers]
    exact done
  · rintro ⟨left,right⟩
    have ne := (decode_iff d (start c d) ts).mpr ⟨Nat.le_of_eq left,Nat.le_of_eq right⟩
    cases hit : decode d (start c d) ts with
    | none => exact (ne hit).elim
    | some u =>
      obtain ⟨ledger,ids,_⟩ := accepts hit
      exact ⟨u.log,⟨u.workers,u.current,ledger.trace,(complete_iff hit).mpr ⟨left,right⟩⟩,ids⟩

#print axioms conserve
#print axioms decode_iff
#print axioms complete_iff
#print axioms launch_complete_iff
end Theseus.Framework.Protocol.Schedule
