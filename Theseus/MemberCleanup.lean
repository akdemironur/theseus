import Theseus.Cleanup
import Theseus.ControlSteps
import Theseus.MemoryRules

namespace Theseus

private theorem differentPhase (x y : Phase) : (x != y) = true ↔ x ≠ y := by
  cases x <;> cases y <;> decide

theorem PendingMember.action {m : Memory} (h : PendingMember m f d a) :
    m.fieldActions [f] = [(d, .loc a)] := by
  cases h with
  | registered ref addr block dest => simp [Memory.fieldActions, ref, addr, block, dest, guard]
  | ordinary ref addr block dest hr he =>
    simp [Memory.fieldActions, ref, addr, block, dest, guard, differentPhase, hr, he]

theorem no_pending_action {m : Memory} {f : Member} (no : ∀ d a, ¬PendingMember m f d a) :
    m.fieldActions [f] = [] := by
  cases ref : f.isRef with
  | true => exact m.fieldActions_reference _ ref
  | false =>
    cases addr : f.binding with
    | none => simp [Memory.fieldActions, ref, addr, guard]
    | some a =>
      rcases block : m.blocks[a.block]? with _ | (_ | b)
      · simp [Memory.fieldActions, ref, addr, block, guard]
      · simp [Memory.fieldActions, ref, addr, block, guard]
      cases dest : b.destructor with
      | some d => exact (no d a (.registered ref addr block dest)).elim
      | none =>
        by_cases hr : b.phase = .reserved
        · simp [Memory.fieldActions, ref, addr, block, guard, dest, hr, differentPhase]
        by_cases he : b.phase = .ended
        · simp [Memory.fieldActions, ref, addr, block, guard, dest, he, differentPhase]
        exact (no "" a (.ordinary ref addr block dest hr he)).elim

theorem memberCleanup_iff {m : Memory} :
    MemberCleanup m fields k code ↔
      (m.fieldActions fields).map (fun (d,obj) => Instr.destroy d obj) ++ k = code := by
  induction fields generalizing k with
  | nil =>
    constructor
    · rintro ⟨⟩; rfl
    · rintro rfl; exact .nil
  | cons f fs ih =>
    rw [show f :: fs = [f] ++ fs from rfl, m.fieldActions_append, List.map_append, List.append_assoc]
    constructor
    · intro h
      cases h with
      | skip no rest => simpa [no_pending_action no] using ih.mp rest
      | push pending rest => simpa [pending.action] using ih.mp rest
    · intro h
      by_cases pending : ∃ d a, PendingMember m f d a
      · obtain ⟨d,a,first⟩ := pending
        exact .push first (ih.mpr (by simpa [first.action] using h))
      · have no : ∀ d a, ¬PendingMember m f d a := by simpa using pending
        exact .skip no (ih.mpr (by simpa [no_pending_action no] using h))

end Theseus
