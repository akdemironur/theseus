import Theseus.Control
import Theseus.Partition

namespace Theseus.Memory

/-- The complete object stays in the current initializer's cleanup list.
    An exception before the binding succeeds still leaves the cleanup
    obligations in their original scope. -/
inductive Mark (m : Memory) (obj : Value) : Checked Memory → Prop where
  | error : m.extensionTarget obj = .error f → Mark m obj (.error f)
  | remember {inner outer : Scope} : m.extensionTarget obj = .ok (rootId, inner, outer, rest) →
      Mark m obj (.ok {m with scopes :=
        {inner with extended := rootId :: inner.extended} :: outer :: rest})

/-- [class.temporary]/6–7. Transfer only the result root and selected
    materializations. Both subsequences retain their cleanup order. -/
inductive Promotion (m : Memory) (obj : Value) : Checked Memory → Prop where
  | error : m.extensionTarget obj = .error f → Promotion m obj (.error f)
  | move {inner outer : Scope} :
      m.extensionTarget obj = .ok (rootId, inner, outer, rest) →
      Separated (movesWith inner rootId) inner.owned owners others →
      Separated (cleanupMoves inner rootId) inner.exits moves stays →
      Promotion m obj (.ok {m with scopes :=
        {inner with owned := others, exits := stays, extended := []} ::
        {outer with owned := owners ++ outer.owned, exits := moves ++ outer.exits} :: rest})

theorem mark_iff : Mark m obj result ↔ m.markExtension obj = result := by
  constructor
  · intro h
    cases h with
    | error he | remember he => simp [markExtension, he]; rfl
  · rintro rfl
    rcases h : m.extensionTarget obj with f | ⟨rootId, inner, outer, rest⟩ <;> simp only [markExtension, h]
    · exact .error h
    · exact .remember h

theorem promotion_iff : Promotion m obj result ↔ m.promote obj = result := by
  constructor
  · intro h
    cases h with
    | error he => simp [promote, he]; rfl
    | move he ho hx =>
      unfold cleanupMoves at hx
      simp only [promote, moveSelected, he, Bind.bind, Except.bind,
        separated_iff.mp ho, separated_iff.mp hx]
      rfl
  · rintro rfl
    rcases h : m.extensionTarget obj with f | ⟨rootId, inner, outer, rest⟩ <;> simp only [promote, h]
    · exact .error h
    · exact .move h (separated_iff.mpr rfl) (separated_iff.mpr rfl)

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

/-- A reference owns no result object. The two partitions depend only on
    completed materializations, including when none were selected. -/
inductive MarkedPromotion (m : Memory) : Checked Memory → Prop where
  | missing : m.scopes = [] → MarkedPromotion m (.error (.unsupported "no enclosing scope"))
  | single : m.scopes = [s] → MarkedPromotion m (.error (.unsupported "no enclosing scope"))
  | move {inner outer : Scope} : m.scopes = inner :: outer :: rest →
      Separated inner.extended.contains inner.owned owners others →
      Separated (selectedCleanup inner.extended.contains) inner.exits moves stays →
      MarkedPromotion m (.ok {m with scopes :=
        {inner with owned := others, exits := stays, extended := []} ::
        {outer with owned := owners ++ outer.owned, exits := moves ++ outer.exits} :: rest})

theorem markedPromotion_iff : MarkedPromotion m result ↔ m.commitMarked = result := by
  constructor
  · intro h
    cases h with
    | missing he | single he => simp [commitMarked, he]
    | move he ho hx =>
      simp only [commitMarked, he, moveSelected, separated_iff.mp ho, separated_iff.mp hx]
  · rintro rfl
    unfold commitMarked
    split
    · rename_i inner outer rest h
      exact .move h (separated_iff.mpr rfl) (separated_iff.mpr rfl)
    · rename_i h
      cases he : m.scopes with
      | nil => exact .missing he
      | cons s ss =>
        cases ss with
        | nil => exact .single he
        | cons x xs => exact False.elim (h s x xs he)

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

/-- Both lifetime operations leave the glvalue on the stack for binding. -/
inductive Extension (i : Info) (k : Code) (action : Value → Checked Memory → Prop) :
    Stack → State → Prop where
  | empty : Extension i k action [] (checked i (.error (.unsupported "empty operand stack")))
  | fault : action obj (.error f) → Extension i k action (obj :: vs) (checked i (.error f))
  | success : action obj (.ok m') → Extension i k action (obj :: vs) (.live k (obj :: vs) m')

def extendScope (i : Info) (k : Code) (action : Value → Checked Memory) (vs : Stack) : State :=
  checked i do
    let (obj, _) ← pop vs
    return .live k vs (← action obj)

theorem extension_iff {rule : Value → Checked Memory → Prop} {action : Value → Checked Memory}
    (spec : ∀ obj result, rule obj result ↔ action obj = result) :
    Extension i k rule vs t ↔ extendScope i k action vs = t := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | fault h | success h =>
      simp [extendScope, pop, Bind.bind, Except.bind, (spec _ _).mp h] <;> rfl
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v vs =>
      cases h : action v <;> simp only [extendScope, pop, Bind.bind, Except.bind, h]
      · exact .fault ((spec _ _).mpr h)
      · exact .success ((spec _ _).mpr h)

theorem markExtension_iff :
    Extension i k (Memory.Mark m) vs t ↔ extendScope i k m.markExtension vs = t :=
  extension_iff fun _ _ => Memory.mark_iff

theorem commitReference_iff :
    Extension i k (fun _ => Memory.MarkedPromotion m) vs t ↔
      extendScope i k (fun _ => m.commitMarked) vs = t :=
  extension_iff fun _ _ => Memory.markedPromotion_iff

/-- [dcl.init.ref]. The reference binds after evaluation and before
    full-expression cleanup. There need not be a materialization. -/
inductive ReferencePlan (x : Param) (k : Code) (vs : Stack) (m : Memory) : Expr → State → Prop where
  | simple : (∀ i a, e ≠ .cleanup i a) →
      ReferencePlan x k vs m e (.live (.eval e :: .bind e.info x :: k) vs m)
  | scope : ReferencePlan x k vs m (.cleanup i a)
      (.live (.eval a :: .commitReference i :: .bindOuter i x :: .leave :: k) vs m.enter)

theorem referencePlan_iff :
    ReferencePlan x k vs m e t ↔ referenceCode x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | scope => rfl
    | simple hn => cases e <;> first | rfl | exact False.elim (hn _ _ rfl)
  · rintro rfl
    cases e <;> first | exact .scope | apply ReferencePlan.simple; intro _ _ h; cases h

theorem promoteObject_iff :
    Extension i k (Memory.Promotion m) vs t ↔ promoteObject i k vs m = t :=
  extension_iff (action := m.promote) fun _ _ => Memory.promotion_iff

end Theseus
