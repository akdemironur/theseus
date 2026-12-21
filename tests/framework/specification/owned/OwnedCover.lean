import Theseus.Explore
import Theseus.Library.Dynamic.Events

/-! Every live node has a child and all operational choices are mandatory.
    A certificate can close only at an actual final state. -/
namespace TransferCheck.Cover
open Theseus AllocationTrace

abbrev Test := List Event → Outcome → Bool

inductive Tree (p : Program) (test : Test) : State → List Event → Prop where
  | done : test seen result = true → Tree p test (.final result) seen
  | live : (∃ t, Step p .all (.live k vs m) t) →
      (∀ t, Step p .all (.live k vs m) t →
        Tree p test t (seen ++ observe (.live k vs m) t)) →
      Tree p test (.live k vs m) seen

variable {p : Program} {test : Test} {s t : State} {seen w : List Event} {o : Outcome}

/-- Consume any finite derivation. No rank or search limit occurs in this theorem. -/
theorem Tree.after (full : Tree p test s seen) (walk : Projection p .all s w t) :
    Tree p test t (seen ++ w) := by
  induction walk generalizing seen with
  | refl => simpa
  | cons step _ ih =>
    cases full with
    | done => cases step
    | live _ all =>
      rw [← List.append_assoc]
      exact ih (all _ step)

theorem Tree.every (full : Tree p test s []) (walk : Projection p .all s w (.final o)) :
    test w o = true := by
  cases full.after walk with
  | done ok => exact ok

/-- Height is a way to build a tree, never a way to accept a live leaf. -/
def build (p : Program) (test : Test) : Nat → State → List Event → Bool
  | _, .final o, seen => test seen o
  | 0, .live .., _ => false
  | n+1, s@(.live ..), seen =>
    let children := successors p (choiceArity p s) s
    children.1.all fun t => build p test n t (seen ++ observe s t)

theorem sound {n : Nat} (valid : build p test n s seen = true) : Tree p test s seen := by
  induction n generalizing s seen with
  | zero =>
    cases s with
    | final => exact .done valid
    | live => cases valid
  | succ n ih =>
    cases s with
    | final => exact .done valid
    | live k vs m =>
      apply Tree.live
      · rcases progress p (.live k vs m) with ⟨_,no⟩ | ⟨_,t,go⟩
        · cases no
        · exact ⟨t,step_sound go⟩
      · intro t h
        apply ih
        exact List.all_eq_true.mp valid t (successors_complete p _ _ t
          (by simp [successors,Nat.le_max_right]) h)

#print axioms Tree.after
#print axioms Tree.every
#print axioms sound
end TransferCheck.Cover
