import Theseus.Interface.Execution
/-! Evaluate all orders on open numeric inputs. Retaining the leaves avoids
evaluating integer equalities on uninstantiated terms. Missing, incomplete or
non-quiet paths cannot be used to justify a numeric result. -/
namespace Theseus.Interface
open Logic

def leaves (p : Program) (arity : Nat) : Nat → State → List (Option Int)
  | _, .final (.normal z) => [some z]
  | _, .final _ => [none]
  | 0, .live .. => [none]
  | n+1, s@(.live ..) =>
    let xs := successors p arity s
    if xs.2 then
      xs.1.flatMap fun t =>
        if (RollbackTrace.observe s t).isEmpty then leaves p arity n t else [none]
    else [none]

theorem leaves_sound {p : Program} {arity fuel : Nat} {s : State} {z : Int}
    (ok : ∀ v ∈ leaves p arity fuel s, v = some z) : To p s (.final (.normal z)) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final o => cases o <;> simp [leaves] at ok; subst_vars; exact .refl
    | live => simp [leaves] at ok
  | succ n ih =>
    cases s with
    | final o => cases o <;> simp [leaves] at ok; subst_vars; exact .refl
    | live k vs m =>
      rw [leaves] at ok
      let u := State.live k vs m
      by_cases full : (successors p arity u).2 = true
      · rw [ite_eq_left full] at ok
        have each (t : State) (ht : Step p .all u t) :
            Quiet u t ∧ To p t (.final (.normal z)) := by
          have all : ∀ v ∈ (if (RollbackTrace.observe u t).isEmpty then leaves p arity n t else [none]), v = some z :=
            fun v hv => ok v (List.mem_flatMap.mpr ⟨t,successors_complete _ _ _ _ full ht,hv⟩)
          split at all
          · rename_i e
            exact ⟨List.isEmpty_iff.mp e,ih all⟩
          · simp at all
        exact Segment.next (w := []) (v := []) (fun t ht => (each t ht).1) (fun t ht => (each t ht).2)
      · rw [ite_eq_right full] at ok
        simp at ok

theorem returnsOfLeaves {p : Program} {s : State} {z : Int}
    (arity fuel count : Nat)
    (check : leaves p arity fuel s = List.replicate count (some z)) :
    To p s (.final (.normal z)) := by
  apply leaves_sound (arity := arity) (fuel := fuel)
  intro v mem
  rw [check, List.mem_replicate] at mem
  exact mem.2

theorem reachesOfSegment {p : Program} {s t : State} {word : List RollbackTrace.Event}
    (h : Segment p s t word) : Reaches p .all s t := by
  induction h with
  | refl => exact .refl
  | @next k vs m _ _ _ _ _ ih =>
    rcases progress p (.live k vs m) with ⟨_, hf⟩ | ⟨_, u, hu⟩
    · cases hf
    · exact .cons (step_sound hu) (ih u (step_sound hu))
end Theseus.Interface
