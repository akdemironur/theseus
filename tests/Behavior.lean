import Theseus.Logic.SegmentSound

open Theseus Behavior Logic

-- A caller can execute arbitrary code after the return point.
example (p : Program) (k : Code) (vs : Stack) (m : Memory) (v : Value) :
    MustReach p (.live (.push v :: k) vs m) (.live k (v :: vs) m)
      (fun x y => RollbackTrace.observe x y = []) :=
  To.sound (Segment.one rfl rfl)

-- A final fault is a maximal run. It cannot be ignored as a dead end.
example (p : Program) (k : Code) (vs : Stack) (m : Memory) :
    ¬ MustReach p (.final (.fault (.ub "early"))) (.live k vs m) := by
  intro h
  let ρ : Nat → State := fun _ => .final (.fault (.ub "early"))
  have run : Run p (ρ 0) ρ := by
    refine ⟨rfl, fun _ => .inr ⟨?_, rfl⟩⟩
    rintro ⟨_, step⟩
    cases step
  obtain ⟨_, eq, _⟩ := h.2 ρ run
  cases eq

-- Even the first step must satisfy the observation predicate.
example (p : Program) (k : Code) (vs : Stack) (m : Memory) :
    ¬ MustReach p (.live k vs m) (.final (.normal 0)) (fun _ _ => False) := by
  intro h
  obtain ⟨ρ, run⟩ := h.1
  obtain ⟨n, target, steps⟩ := h.2 ρ run
  cases n with
  | zero => rw [run.1] at target; cases target
  | succ n => exact (steps 0 (Nat.zero_lt_succ n)).2

#print axioms Theseus.Logic.Segment.sound
#print axioms Theseus.Logic.To.sound
