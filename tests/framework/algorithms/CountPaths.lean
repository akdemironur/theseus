import Theseus.Logic.Segment

/-! Short silent paths for concrete clients. A straight segment requires a
unique successor at every step. A diamond requires that both continuations
reach the specified join. A fault or any omitted choice fails the check. -/
namespace Theseus.Tests.Silent
open Logic CoreLife RollbackTrace

def straight (p : Program) : Nat → State → Option State
  | 0, s => some s
  | n+1, s@(.live _ _ _) =>
    match outgoing p s with
    | [u] => if (observe s u).isEmpty then straight p n u else none
    | _ => none
  | _+1, .final _ => none

variable {p : Program} {s t : State} {n : Nat}
theorem sound (ok : straight p n s = some t) : To p s t := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj ok
    exact .refl
  | succ n ih =>
    cases s with
    | final => cases ok
    | live k vs m =>
      rw [straight] at ok
      split at ok
      · rename_i u h
        split at ok
        · rename_i empty
          exact To.step h (List.isEmpty_iff.mp empty) (ih ok)
        · contradiction
      · contradiction

def arm (p : Program) (n : Nat) (second : Bool) : State → Option State
  | s@(.live _ _ _) =>
    match outgoing p s with
    | [x,y] =>
      let u := if second then y else x
      if (observe s u).isEmpty then straight p n u else none
    | _ => none
  | .final _ => none

theorem diamond {a b : Nat}
    (l : arm p a false s = some t) (r : arm p b true s = some t) : To p s t := by
  cases s with
  | final => cases l
  | live =>
    rw [arm] at l r
    split at l
    · rename_i x y h
      simp only [h,Bool.false_eq_true,ite_true,ite_false] at l r
      split at l <;> try contradiction
      split at r <;> try contradiction
      refine To.fork h (List.isEmpty_iff.mp ?_) (List.isEmpty_iff.mp ?_) (sound l) (sound r)
      all_goals assumption
    · contradiction

end Theseus.Tests.Silent
