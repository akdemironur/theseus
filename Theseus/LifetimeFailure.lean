import Theseus.LifetimeBuild

namespace Theseus.Lifetime

variable {p : Program} {n : String} {cost left : Nat} {allow : Bool} {ns : List String}
  {r : Request p n cost} {m : Memory} {ex : ExceptionObject} {pre : Code} {s : Scope}

theorem Slots.empty {a i ns fs} (h : Slots m a i ns fs) : m.fieldActions fs = [] := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ here _ ih =>
    rw [← List.singleton_append, Memory.fieldActions_append, ih]
    simp +decide [Memory.fieldActions, slot, here, freshBlock, guard]

theorem skip_body (ns : List String) (fail : Bool) (ex : ExceptionObject)
    (n : String) (a : Addr) (k : Code) :
    nextUnwind ex (bodyCode ns fail ++ callTail n a k) =
      .cleanup [.leave] (.drop :: .register (dtor n) (.loc a) :: k) := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The failing activation has recovered its own remaining obligations.
It may still own one *ended* field provisionally. It cannot register
itself, and resumes the old propagation only after the forest drains. -/
theorem Cursor.unwind (c : Cursor r allow ns left) (failure : r.failure)
    (world : World p r.g m (c.kids ++ r.q))
    (budget : bill m (c.kids ++ r.q) ≤ bill r.start r.q + cost)
    (frame : Outside r.start m r.a r.g)
    (parent : m.blocks[r.a.block]? = some (some c.b))
    (ptr : m.blocks[c.j]? = some (some (thisBlock n r.a)))
    (sc : m.scopes = s :: r.outer)
    (top : s = thisScope c.j ∨ ∃ i b, s = {thisScope c.j with owned := [i,c.j]} ∧
      m.blocks[i]? = some (some b) ∧ b.storage = .member)
    (suffix : ∀ out : Memory, (∀ i, i ≠ c.j → out.blocks[i]? = m.blocks[i]?) →
      out.fieldActions c.rest = [])
    (raised : Raised r.g m ex)
    (skip : nextUnwind ex (pre ++ callTail n r.a r.k) =
      .cleanup [.leave] (.drop :: .register (dtor n) (.loc r.a) :: r.k)) :
    Safe p true (c.kids ++ r.q) (.live (.propagate ex :: (pre ++ callTail n r.a r.k)) [] m) := by
  have early := c.active.earlier
  have older := r.later
  refine ctor_unwind world (by omega) sc ptr top skip c.sep ?_
  intro out w scopes size keep
  have present := (keep _ (Nat.ne_of_lt early)).trans parent
  have raised' : Raised r.g out ex := by
    apply raised.keep
    intro i _ pos
    have diff : i ≠ c.j := by
      rintro rfl
      rw [ptr] at pos
      cases (congrArg Block.storage (Option.some.inj (Option.some.inj pos)))
    exact (keep _ diff).trans pos
  have fields : c.b.fields = c.first ++ c.rest := by rw [c.shape]; rfl
  have actions : out.fieldActions c.b.fields = c.acts := by
    rw [fields, Memory.fieldActions_append, suffix out keep, List.nil_append]
    exact c.matchesPrefix _ w.pending.left
  have apart := w.pending.left.avoid present (.inl (by rw [c.active.phase]; decide))
  have total := r.room
  simp only [bill, List.length_append] at budget total
  refine member_schedule present (.inl c.active.phase)
    (by rw [c.shape]; exact ⟨n,r.site.ty⟩) c.active.plain actions w ?_
  refine c.forest.drain w (fun _ _ => .past trivial .pending) (by omega) ?_
  intro dead wd shift
  have same := shift.keep _ (Nat.ne_of_gt older) apart _ present
  refine failure dead ex (c.first ++ c.rest) c.bytes wd (shift.scopes.trans scopes)
    (by rw [← c.shape]; exact same) ?_ ?_ ?_
  · intro i ne diff b old
    have lt := (Array.getElem?_eq_some_iff.mp old).choose
    have first := c.range
    have last := c.limit
    exact shift.keep _ diff (fun h => Nat.not_le_of_lt lt (c.newer _ h)) _
      ((keep i (by omega)).trans (frame i ne diff b old))
  · have := shift.bound
    unfold bill
    omega
  · exact raised'.keep fun i ne h => shift.keep _ ne (w.pending.left.avoid h (.inr (.inl rfl))) _ h

theorem Cursor.raise (c : Cursor r allow [] 0) (failure : r.failure) :
    Safe p false (c.kids ++ r.q)
      (.live (.exec throwStmt :: callTail n r.a r.k) [] c.m) := by
  have pend := c.world.pending
  have room := r.room
  have budget := c.budget
  simp only [bill] at room budget
  have old := c.fits
  have earlier := c.active.earlier
  have lt := r.later
  have keep (i) (h : i < c.m.blocks.size) : (raisedStore c.m).blocks[i]? = c.m.blocks[i]? := by
    simp [raisedStore, Array.getElem?_push, Nat.ne_of_lt h]
  have lifted : Pending (raisedStore c.m) (c.kids ++ r.q) :=
    pend.preserve fun x mem =>
      (keep _ (Array.getElem?_eq_some_iff.mp (pend.get _ mem)).choose).trans (pend.get _ mem)
  have clear : Clear (.drop :: callTail n r.a r.k) :=
    (((r.clear.cons (cmd := .register _ _) (by simp)).cons (cmd := .drop) (by simp)).cons
      (cmd := .endCall _ _) (by simp)).cons (cmd := .drop) (by simp)
  refine .silent c.world.protect .discard rfl rfl ?_
  refine .silent c.world.protect .raise rfl rfl ?_
  refine .silent c.world.protect .lit rfl rfl ?_
  refine .fail (ex := caughtEx c.m) (out := raisedStore c.m) (rest := []) pend c.world.heap
    ⟨_,_,_,_,_,rfl,c.active.present,c.active.phase⟩
    (.throwValue (.scalar c.world.runtime (by simp) (allocate_exception (by omega)))
      (.proceed (by intro h; cases h with | active bad => exact clear _ bad))) ?_
  refine c.unwind (pre := [.drop]) failure
    ⟨(raised_frame c.world.shared).shared, c.world.lookup, c.world.runtime,
      c.world.helperFn, lifted, c.world.apart, (raised_frame c.world.shared).heap c.world.heap⟩ ?_ ?_
    ((keep _ (by omega)).trans c.active.present) ((keep _ old).trans c.active.ptr)
    c.active.scopes (.inl rfl) ?_ ?_ rfl
  · simp only [bill, raisedStore, Array.size_push]; omega
  · intro i ne diff b h
    have inside := (Array.getElem?_eq_some_iff.mp h).choose
    have := c.range
    have := c.limit
    exact (keep _ (by omega)).trans (c.frame.outside i ne diff b h)
  · intro out _
    have empty : c.rest = [] := by
      have h := c.slots.names
      simpa using h
    rw [empty]; rfl
  · exact ⟨⟨c.m.blocks.size,0⟩,rfl,by simp; omega,by simp [raisedStore]⟩

end Theseus.Lifetime
