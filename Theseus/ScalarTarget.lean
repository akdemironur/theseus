import Theseus.Replacement
import Theseus.LocalTarget

namespace Theseus.Memory

abbrev scalarOwner? := localOwner?

theorem scalarTarget_iff {name owner : String} :
    ScalarTarget m name owner ↔ m.scalarOwner? name = some owner :=
  localTarget_iff

def changeSelected (m : Memory) (name : String) (action : ScalarAction) :
    Except Fault (String × Memory × Addr) := do
  let some owner := m.scalarOwner? name | throw (.unsupported "expected a complete automatic int")
  let (out, a) ← m.changeScalar owner action
  return (owner, out, a)

theorem selectedTransition_iff {name : String} :
    SelectedTransition m name action result ↔ m.changeSelected name action = result := by
  constructor
  · intro h
    cases h with
    | change target step | failure target step =>
      simp [changeSelected, scalarTarget_iff.mp target, scalarTransition_iff.mp step]; rfl
    | absent no =>
      have none : m.scalarOwner? name = Option.none := by
        cases h : m.scalarOwner? name with
        | none => rfl
        | some id => exact (no id (scalarTarget_iff.mpr h)).elim
      simp [changeSelected, none]; rfl
  · rintro rfl
    cases h : m.scalarOwner? name with
    | none =>
      simp only [changeSelected, h]
      exact .absent (by intro id target; simpa [h] using scalarTarget_iff.mp target)
    | some id =>
      have target := scalarTarget_iff.mpr h
      rcases hs : m.changeScalar id action with f | ⟨out, a⟩ <;> simp only [changeSelected, h, hs]
      · exact .failure target (scalarTransition_iff.mpr hs)
      · exact .change target (scalarTransition_iff.mpr hs)

end Theseus.Memory
