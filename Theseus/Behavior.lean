import Theseus.RollbackTrace

/-! Public execution properties. Only the unrestricted transition relation
    determines a run. No interpreter, search budget or proof rules enter it. -/
namespace Theseus.Behavior

/-- Extend finite executions by repeating the last state. In particular a
    fault or a stuck machine cannot disappear from a universal quantifier. -/
def Run (p : Program) (s : State) (ρ : Nat → State) : Prop :=
  ρ 0 = s ∧ ∀ i, Step p .all (ρ i) (ρ (i+1)) ∨
    ((¬ ∃ u, Step p .all (ρ i) u) ∧ ρ (i+1) = ρ i)

/-- Every execution reaches the cut in finite time. Only real transitions
    through the cut are counted. The caller's subsequent steps are free.
    A specification can additionally constrain each transition, for example
    by requiring the lifetime observation to be empty. -/
def MustReach (p : Program) (s t : State)
    (allow : State → State → Prop := fun _ _ => True) : Prop :=
  (∃ ρ, Run p s ρ) ∧ ∀ ρ, Run p s ρ →
    ∃ n, ρ n = t ∧ ∀ i < n, Step p .all (ρ i) (ρ (i+1)) ∧ allow (ρ i) (ρ (i+1))

theorem exists_run (p : Program) (s : State) : ∃ ρ, Run p s ρ := by
  classical
  have total (x : State) : ∃ y, Step p .all x y ∨
      ((¬ ∃ u, Step p .all x u) ∧ y = x) := by
    by_cases h : ∃ u, Step p .all x u
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, .inl hu⟩
    · exact ⟨x, .inr ⟨h, rfl⟩⟩
  let advance (x : State) := Classical.choose (total x)
  let ρ (n : Nat) : State := Nat.rec (motive := fun _ => State) s (fun _ x => advance x) n
  exact ⟨ρ, rfl, fun i => Classical.choose_spec (total (ρ i))⟩

end Theseus.Behavior
