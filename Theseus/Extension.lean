import Theseus.Cleanup
import Theseus.ControlSteps

namespace Theseus.Memory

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

end Theseus.Memory

namespace Theseus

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
