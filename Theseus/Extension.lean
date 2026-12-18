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
      simp only [promote, he, Bind.bind, Except.bind, separated_iff.mp ho, separated_iff.mp hx]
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

theorem promoteObject_iff :
    Extension i k (Memory.Promotion m) vs t ↔ promoteObject i k vs m = t :=
  extension_iff (action := m.promote) fun _ _ => Memory.promotion_iff

end Theseus
