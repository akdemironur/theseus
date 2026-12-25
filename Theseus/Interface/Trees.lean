import Theseus.Interface.Compact
import Theseus.Interface.Exact

/-! Multiple adaptive proof choices. Inputs can be infinite in number.
The same key always receives the same answer, across all obligations.
The tree chooses a target, not the evaluation order of the C++ machine. -/
namespace Theseus.Interface.Shared
open Theseus Theseus.Behavior Theseus.Logic

inductive Tree where
  | leaf (t : State)
  | ask (key : Nat) (yes no : Tree)

def Tree.select : Tree → Shared.Policy → State
  | .leaf t, _ => t
  | .ask k yes no, d => if d k then yes.select d else no.select d

theorem Tree.localSelection (t : Tree) (d : Shared.Policy) :
    ∃ n, ∀ d', Agrees d d' n → t.select d = t.select d' := by
  induction t with
  | leaf t => exact ⟨0, fun _ _ => rfl⟩
  | ask k yes no hy hn =>
    cases e : d k
    · obtain ⟨n,h⟩ := hn
      refine ⟨max (k+1) n, fun q eq => ?_⟩
      have same := (eq k (by omega)).symm.trans e
      simpa only [Tree.select, e, same, Bool.false_eq_true, ↓reduceIte] using
        h q (fun i hi => eq i (by omega))
    · obtain ⟨n,h⟩ := hy
      refine ⟨max (k+1) n, fun q eq => ?_⟩
      have same := (eq k (by omega)).symm.trans e
      simpa only [Tree.select, e, same, ↓reduceIte] using
        h q (fun i hi => eq i (by omega))

variable {X : Type} (p : Program) (start : X → State) (plans : X → Tree)

def failure (c : X × (Nat → State)) (d : Shared.Policy) : Prop :=
  Run p (start c.1) c.2 ∧
    ¬ ∃ n, c.2 n = (plans c.1).select d ∧
      ∀ i < n, Step p .all (c.2 i) (c.2 (i+1)) ∧ Quiet (c.2 i) (c.2 (i+1))

theorem refutation :
    (¬ ∃ d, ∀ x, To p (start x) ((plans x).select d)) ↔
      ∃ cs, Covers (failure p start plans) cs := by
  classical
  have loc : LocalFailure (failure p start plans) := by
    rintro d ⟨⟨x,r⟩,hr,no⟩
    obtain ⟨n,eq⟩ := (plans x).localSelection d
    refine ⟨(x,r),n,fun q h => ⟨hr,?_⟩⟩
    simpa only [eq q h] using no
  rw [← finiteCover _ loc]
  constructor
  · intro impossible d
    obtain ⟨x,hx⟩ := Classical.not_forall.mp (fun h => impossible ⟨d,h⟩)
    apply Classical.byContradiction
    intro no
    apply hx
    exact complete ⟨exists_run p (start x),fun r hr =>
      Classical.byContradiction (fun bad => no ⟨(x,r),hr,bad⟩)⟩
  · rintro allBad ⟨d,sol⟩
    obtain ⟨⟨x,r⟩,hr,bad⟩ := allBad d
    exact bad ((sol x).sound.2 r hr)
end Theseus.Interface.Shared
