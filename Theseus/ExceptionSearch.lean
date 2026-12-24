import Theseus.Unwinding

namespace Theseus

private def searchFrame (ex : ExceptionObject) : Instr → Option Bool
  | .propagate _ => some true
  | .barrier => some false
  | .handler hs _ =>
    if hs.any (fun (x, _) => x.all fun p => p.ty == ex.ty) then some false else none
  | _ => none

def escapesCleanup (ex : ExceptionObject) (k : Code) : Bool :=
  (k.findSome? (searchFrame ex)).getD false

private theorem searchPast_iff : SearchPast ex cmd ↔ searchFrame ex cmd = none := by
  unfold SearchPast searchFrame
  split <;> simp_all [List.any_eq_true]

private theorem pending_iff :
    searchFrame ex cmd = some true ↔ ∃ old, cmd = Instr.propagate old := by
  unfold searchFrame
  split <;> simp_all

theorem escapesCleanup_iff : EscapesCleanup ex k ↔ escapesCleanup ex k = true := by
  induction k with
  | nil => constructor <;> intro h <;> cases h
  | cons cmd k ih =>
    constructor
    · intro h
      cases h with
      | pending => rfl
      | past skip rest =>
        simp [escapesCleanup, List.findSome?, searchPast_iff.mp skip] at *
        exact ih.mp rest
    · intro h
      cases frame : searchFrame ex cmd with
      | none =>
        exact .past (searchPast_iff.mpr frame)
          (ih.mpr (by simpa [escapesCleanup, List.findSome?, frame] using h))
      | some b =>
        cases b with
        | false => simp [escapesCleanup, List.findSome?, frame] at h
        | true => obtain ⟨_, rfl⟩ := pending_iff.mp frame; exact .pending

def escapingThrow : State → Bool
  | .live (.propagate ex :: k) _ _ => escapesCleanup ex k
  | _ => false

theorem escapingThrow_iff : EscapingThrow s ↔ escapingThrow s = true := by
  constructor
  · rintro ⟨h⟩; exact escapesCleanup_iff.mp h
  · unfold escapingThrow
    split
    · exact fun h => .active (escapesCleanup_iff.mpr h)
    · simp

def enterUnwind (s : State) : State :=
  if escapingThrow s then .final (.terminated "exception escaped cleanup during unwinding") else s

theorem exceptionEntry_iff : ExceptionEntry s t ↔ enterUnwind s = t := by
  constructor
  · intro h
    cases h with
    | stop h => simp [enterUnwind, escapingThrow_iff.mp h]
    | proceed h => simp [enterUnwind, mt escapingThrow_iff.mpr h]
  · rintro rfl
    unfold enterUnwind
    split
    · exact .stop (escapingThrow_iff.mpr (by assumption))
    · exact .proceed (mt escapingThrow_iff.mp (by assumption))

end Theseus
