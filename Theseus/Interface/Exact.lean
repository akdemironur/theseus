import Theseus.Logic.SegmentSound

/-!
A semantic experiment on the existing Theseus machine.
No executable search, new inference rule or bound on execution length is assumed.
-/
namespace Theseus.Interface
open Theseus Theseus.Behavior Theseus.Logic

abbrev Quiet (s u : State) := RollbackTrace.observe s u = []

/-- Pick a genuine successor, or stutter only when stuck. If all successors
are quiet and lead to the same target, the 'next' rule is forced.
Otherwise pick a failing successor. -/
private theorem adversary (p : Program) (t s : State) :
    ∃ u, (Step p .all s u ∨ ((¬ ∃ v, Step p .all s v) ∧ u = s)) ∧
      (Quiet s u → To p u t → To p s t) := by
  classical
  by_cases moves : ∃ v, Step p .all s v
  · by_cases good : ∀ u, Step p .all s u → Quiet s u ∧ To p u t
    · obtain ⟨u, h⟩ := moves
      refine ⟨u, .inl h, fun _ _ => ?_⟩
      cases s with
      | final _ => cases h
      | live k vs m =>
        exact Segment.next (w := []) (v := []) (fun y hy => (good y hy).1)
          (fun y hy => (good y hy).2)
    · apply Classical.byContradiction
      intro none
      apply good
      intro u hu
      apply Classical.byContradiction
      intro no
      exact none ⟨u, .inl hu, fun quiet tail => False.elim (no ⟨quiet, tail⟩)⟩
  · exact ⟨s, .inr ⟨moves, rfl⟩, fun _ h => h⟩

/-- The converse of Theseus.Logic.To.sound for the empty observation word.
A bad root admits a run which never reaches t quietly. -/
theorem complete {p : Program} {s t : State} (h : MustReach p s t Quiet) : To p s t := by
  classical
  let next (x : State) := Classical.choose (adversary p t x)
  let ρ (n : Nat) := Nat.rec (motive := fun _ => State) s (fun _ x => next x) n
  have run : Run p s ρ :=
    ⟨rfl, fun i => (Classical.choose_spec (adversary p t (ρ i))).1⟩
  obtain ⟨n, hit, steps⟩ := h.2 ρ run
  have back (j : Nat) : j ≤ n → To p (ρ j) t → To p s t := by
    induction j with
    | zero => exact fun _ tail => tail
    | succ j ih =>
      intro le tail
      exact ih (Nat.le_of_succ_le le)
        ((Classical.choose_spec (adversary p t (ρ j))).2 (steps j le).2 tail)
  apply back n (Nat.le_refl _)
  rw [hit]
  exact .refl

theorem exactSilent {p : Program} {s t : State} :
    To p s t ↔ MustReach p s t Quiet := ⟨To.sound, complete⟩

/-- X is already restricted to admitted inputs. The *choice* of A is
uniform over an observation class. Its proof may inspect all of x. -/
def Feasible {X O A : Type} (view : X → O) (ok : X → A → Prop) : Prop :=
  ∃ choose : O → A, ∀ x, ok x (choose (view x))

/-- Refute every choice at a single observation with a possibly different
input per choice. This is stronger than refuting one proposed strategy. -/
def Conflict {X O A : Type} (view : X → O) (ok : X → A → Prop) : Prop :=
  ∃ anchor, ∀ a, ∃ x, view x = view anchor ∧ ¬ ok x a

theorem alternative {X O A : Type} [Nonempty A] (view : X → O) (ok : X → A → Prop) :
    ¬ Feasible view ok ↔ Conflict view ok := by
  classical
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    have cell : ∀ o, ∃ a, ∀ x, view x = o → ok x a := by
      intro o
      by_cases seen : ∃ y, view y = o
      · obtain ⟨y, rfl⟩ := seen
        apply Classical.byContradiction
        intro impossible
        apply none
        refine ⟨y, fun a => ?_⟩
        apply Classical.byContradiction
        intro lacks
        exact impossible ⟨a, fun x eq => Classical.byContradiction
          (fun bad => lacks ⟨x, eq, bad⟩)⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty A), fun x eq => False.elim (seen ⟨x, eq⟩)⟩
    exact fail ⟨fun o => Classical.choose (cell o), fun x =>
      Classical.choose_spec (cell (view x)) x rfl⟩
  · rintro ⟨y, blocked⟩ ⟨f, works⟩
    obtain ⟨x, eq, no⟩ := blocked (f (view y))
    exact no (eq ▸ works x : ok x (f (view y)))

/-- Quantifier order matters. One action must work for all executions.
Its endpoint may depend on the concrete input, preserving the caller frame. -/
theorem noPlan {X O A : Type} [Nonempty A] (p : Program) (view : X → O)
    (start : X → State) (target : X → A → State) :
    (¬ Feasible view (fun x a => To p (start x) (target x a))) ↔
    ∃ anchor, ∀ a, ∃ x, view x = view anchor ∧
      ∃ ρ, Run p (start x) ρ ∧
        ¬ ∃ n, ρ n = target x a ∧
          ∀ i < n, Step p .all (ρ i) (ρ (i+1)) ∧ Quiet (ρ i) (ρ (i+1)) := by
  classical
  rw [alternative]
  constructor
  · rintro ⟨y, block⟩
    refine ⟨y, fun a => ?_⟩
    obtain ⟨x, eq, bad⟩ := block a
    refine ⟨x, eq, ?_⟩
    apply Classical.byContradiction
    intro allGood
    exact bad (complete ⟨exists_run p (start x), fun ρ run =>
      Classical.byContradiction (fun h => allGood ⟨ρ, run, h⟩)⟩)
  · rintro ⟨y, block⟩
    refine ⟨y, fun a => ?_⟩
    obtain ⟨x, eq, ρ, run, failed⟩ := block a
    exact ⟨x, eq, fun h => failed (h.sound.2 ρ run)⟩
end Theseus.Interface
