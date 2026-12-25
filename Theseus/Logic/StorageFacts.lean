import Theseus.Memory

/-! Local storage facts shared by call frames, constructors and cleanup. -/
namespace Theseus

theorem Memory.noExits (ids : List Nat) : Memory.interleaveExits ids [] = [] := by
  cases ids <;> rfl

/-- Compute a slot after a sequence of pushes. The caller supplies the
layout definitions. Each case is a concrete lookup or an index bound. -/
scoped macro "slot_lookup" "[" layout:term,* "]" : tactic =>
  `(tactic| (simp only [Array.getElem?_push, Array.size_push, $[$layout:term],*]
             repeat' first | rfl | omega | split))

end Theseus
