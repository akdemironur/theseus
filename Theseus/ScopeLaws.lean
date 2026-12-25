import Theseus.Rollback
import Theseus.Extension
import Theseus.Exceptions
import Theseus.MemoryLaws
import Theseus.OrderLaws

namespace Theseus.Memory

theorem target_scopes {m : Memory}
    (h : m.extensionTarget obj = .ok (rootId, inner, outer, rest)) :
    m.scopes = inner :: outer :: rest ∧ rootId ∈ inner.owned := by
  unfold extensionTarget at h
  split at h <;> try contradiction
  cases hs : m.scopes <;> simp [Bind.bind, Except.bind, hs] at h
  all_goals
    repeat' first | contradiction | split at h
    all_goals cases h; simp_all

/-- Nothing has moved yet. In particular an exceptional exit at this
    point sees exactly the old sequence of destructor calls. -/
theorem mark_preserves_cleanup {m out : Memory} (h : m.markExtension obj = .ok out) :
    out.blocks = m.blocks ∧ out.actions = m.actions ∧ out.leave = m.leave := by
  cases mark_iff.mpr h with
  | remember he =>
    simp [actions, leave, (target_scopes he).1]

/-- A successful commit preserves every storage coordinate. Filtering
    the original lists gives the exact new cleanup order in each scope. -/
theorem promote_spec {m out : Memory} (h : m.promote obj = .ok out) :
    out.blocks = m.blocks ∧ ∃ rootId inner outer rest,
      m.scopes = inner :: outer :: rest ∧ rootId ∈ inner.owned ∧
      out.scopes =
        {inner with owned := inner.owned.filter (not ∘ movesWith inner rootId),
                    exits := inner.exits.filter (not ∘ cleanupMoves inner rootId), extended := []} ::
        {outer with owned := inner.owned.filter (movesWith inner rootId) ++ outer.owned,
                    exits := inner.exits.filter (cleanupMoves inner rootId) ++ outer.exits} :: rest := by
  cases promotion_iff.mpr h with
  | move he ho hx =>
    obtain ⟨hs, hi⟩ := target_scopes he
    exact ⟨rfl, _, _, _, _, hs, hi, by rw [← ho.filters.1, ← ho.filters.2, ← hx.filters.1, ← hx.filters.2]⟩

/-- An unselected temporary arm cannot change either scope. -/
theorem unmarked_unchanged {m : Memory} {inner outer : Scope}
    (hs : m.scopes = inner :: outer :: rest) (hn : inner.extended = []) :
    m.commitMarked = .ok m := by
  have no : ∀ entry, selectedCleanup (fun _ => false) entry = false := by
    rintro ⟨_, v⟩
    cases v <;> simp [selectedCleanup]
    split <;> rfl
  have empty : ([] : List Nat).contains = fun _ => false := by funext; simp
  have splitEmpty {α : Type} (xs : List α) : xs.partition (fun _ => false) = ([], xs) := by
    apply separated_iff.mp
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .skip rfl ih
  simp only [commitMarked, hs, moveSelected, hn, empty, funext no, splitEmpty, List.nil_append]
  rw [← hn]
  change (Except.ok {m with scopes := inner :: outer :: rest} : Checked Memory) = .ok m
  rw [← hs]

/-- The exact prefix added to the outer ownership list consists of all
    and only marked roots. Its order follows the original ownership list. -/
theorem marked_owners {m out : Memory} {inner outer : Scope}
    (hs : m.scopes = inner :: outer :: rest) (h : m.commitMarked = .ok out) :
    out.blocks = m.blocks ∧ ∃ localScope parent,
      out.scopes = localScope :: parent :: rest ∧ localScope.extended = [] ∧
      parent.owned = inner.owned.filter inner.extended.contains ++ outer.owned ∧
      localScope.owned = inner.owned.filter (not ∘ inner.extended.contains) ∧
      parent.exits = inner.exits.filter (selectedCleanup inner.extended.contains) ++ outer.exits ∧
      localScope.exits = inner.exits.filter (not ∘ selectedCleanup inner.extended.contains) := by
  cases markedPromotion_iff.mpr h with
  | move he ho hx =>
    rw [hs] at he
    cases he
    exact ⟨rfl, _, _, rfl, rfl, by rw [ho.filters.1], ho.filters.2,
      by rw [hx.filters.1], hx.filters.2⟩

end Theseus.Memory

namespace Theseus

/-- A change of order has no effect on blocks or bindings. Exactly
    the same ownership and cleanup obligations remain in the same scope. -/
theorem Rollback.preserves {m out : Memory} (h : Rollback root m out) :
    out.blocks = m.blocks ∧ ∀ s rest, m.scopes = s :: rest →
      ∃ owners actions, List.Perm owners s.owned ∧ List.Perm actions s.exits ∧
        out.scopes = {s with owned := owners, exits := actions} :: rest := by
  cases h with
  | unchanged =>
    exact ⟨rfl, fun s rest hs => ⟨_, _, .refl _, .refl _, hs⟩⟩
  | empty => exact ⟨rfl, by simp⟩
  | ordered ho ha =>
    refine ⟨rfl, ?_⟩
    intro s rest hs
    cases hs
    exact ⟨_, _, ho.perm, ha.perm, rfl⟩

/-- Storage-only entries have no destructor. If filtering owners into
    cleanup actions gave the original schedule and includes the array,
    the same projection gives the new schedule after reordering. -/
theorem Rollback.aligned {s : Scope} {out : Memory}
    (h : Rollback (some rootId) ⟨bs, s :: rest⟩ out)
    (action : Nat → Option (String × Value))
    (based : ∀ x y, action x = some y → y.2 = .loc ⟨x, 0⟩)
    (scheduled : (action rootId).isSome = true)
    (aligned : s.exits = s.owned.filterMap action) :
    ∃ t, out.scopes = t :: rest ∧ t.exits = t.owned.filterMap action := by
  cases h with
  | ordered owners actions =>
    have projects (select : Nat → Bool) (x : Nat) (y : String × Value)
        (hx : action x = some y) : Memory.selectedCleanup select y = select x := by
      rcases y with ⟨fn, v⟩
      have eq : v = .loc ⟨x, 0⟩ := based _ _ hx
      subst v
      rfl
    refine ⟨_, rfl, ?_⟩
    simp only [← guardOrder_iff.mp actions, ← guardOrder_iff.mp owners, aligned]
    symm
    apply orderGuard_filterMap action s.owned (projects _) (projects _)
    intro x hx
    have eq : x = rootId := by simpa using hx
    exact eq.symm ▸ scheduled

/-- The inductive transition inherits the exact prefix cleanup theorem.
    A malformed attachment cannot reach this live continuation. -/
theorem ElementAttachment.cleanup {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (phase : b.phase = .constructing) (items : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (apart : ∀ x ∈ xs.toList, x.block ≠ a.block ∧ x.block ≠ parent.block)
    (h : ElementAttachment i (.loc parent) k m (.loc a :: vs) (.live k vs out)) :
    ∃ fn, out.memberActions (.loc parent) = (fn, .loc a) :: m.memberActions (.loc parent) := by
  apply Memory.attachElement_cleanup owner phase items present apart
  have live := elementAttachment_iff.mp h
  cases he : m.attachElement (.loc parent) (.loc a) with
  | error f =>
    cases f <;> simp [attachElement, pop, he, Bind.bind, Except.bind, checked, invalid] at live
  | ok result =>
    simp [attachElement, pop, he, Bind.bind, Except.bind, checked, pure, Except.pure] at live
    rw [live]

theorem failed_constructor_cleanup (ex : ExceptionObject) (d : String) (obj : Value) (k : Code) :
    nextUnwind ex (.register d obj :: k) = .cleanup [.destroyMembers obj] k := rfl

theorem rethrow_identity (ex : ExceptionObject) (k : Code) (vs : Stack) (m : Memory) :
    rethrow (.endCatch ex :: k) vs m = .live (.propagate ex :: .endCatch ex :: k) vs m := rfl

/-- A completed class result keeps its exact address, field bindings and
    live phase when the exception mechanism takes over its cleanup. -/
theorem exception_transfer (h : Memory.Completed m obj t) (ty : Ty) :
    let out := m.transfer t .exception
    out.phaseAt t.addr.block = some .live ∧
    exceptionDtor out ⟨ty, obj⟩ = some t.dtor ∧
    out.blocks[t.addr.block]? = some (some
      {t.block with storage := .exception, destructor := some t.dtor}) ∧
    ∀ j, j ≠ t.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have hs := Memory.transfer_spec h .exception
  exact ⟨by simp [Memory.phaseAt, h.nonnull, hs.1, h.live],
    by simp [exceptionDtor, h.location, hs.1], hs.1, hs.2.2.2.2.2⟩

private theorem loc_same {a b : Addr} :
    (Value.loc a == Value.loc b) = true ↔ a = b := by
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  change ((x == y) && (i == j)) = true ↔ _
  simp

/-- The first handler to finish cannot prematurely destroy a class
    exception when an outer handler still refers to the same location. -/
theorem outer_handler_retains (a : Addr) (active : Instr.endCatch ⟨ty, .loc a⟩ ∈ k) :
    releaseException ⟨ty, .loc a⟩ k vs m = .live k vs m :=
  handlerExit_iff.mp (.retain (.active active (by simp [loc_same])))

/-- A final handler hands the original destructor to the normal cleanup
    machine with its own marker removed, even on a pending jump. -/
theorem last_handler_cleanup (h : Memory.Completed m obj t)
    (last : ¬Held ⟨ty, obj⟩ k) :
    releaseException ⟨ty, obj⟩ k vs (m.transfer t .exception) =
      .live (.destroy t.dtor obj :: k) vs (m.transfer t .exception) :=
  handlerExit_iff.mp (.destroy last (exception_transfer h ty).2.1)

theorem rethrow_skips_exit (ty : Ty) (a : Addr) (k : Code) :
    nextUnwind ⟨ty, .loc a⟩ (.endCatch ⟨ty, .loc a⟩ :: k) =
      nextUnwind ⟨ty, .loc a⟩ k := by
  simp [nextUnwind, loc_same]

theorem distinct_handler_cleanup {a b : Addr} (different : a ≠ b) (k : Code) :
    nextUnwind ⟨newTy, .loc b⟩ (.endCatch ⟨oldTy, .loc a⟩ :: k) =
      .cleanup [.endCatch ⟨oldTy, .loc a⟩] k := by
  simp [nextUnwind, loc_same, different]

theorem handler_preserves_jump (j : Jump) (ex : ExceptionObject) (k : Code) :
    unwind j (.endCatch ex :: k) = .endCatch ex :: .jump j :: k := rfl

end Theseus
