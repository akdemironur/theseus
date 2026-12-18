import Theseus.Run

namespace Theseus

/-- Fixed path to a checkpoint. A final state stutters after termination. -/
def atStep (p : Program) : Nat → State
  | 0 => initial p
  | n+1 => match step p (atStep p n) with
    | some (_, t) => t
    | none => atStep p n

theorem atStep_reachable (p : Program) (n : Nat) : Reaches p mode (initial p) (atStep p n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [atStep]
    cases e : step p (atStep p n) with
    | none => exact ih
    | some pair => exact ih.trans (.cons (step_sound e) .refl)

end Theseus
