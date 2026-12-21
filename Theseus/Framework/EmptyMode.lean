import Theseus.Framework.EmptyCall
import Theseus.Framework.Discover

/-! Optional extension for a completed discovery namespace. Reuse the
    allocated proof unchanged. Evaluate the actual initializer, prove
    a false test and infer the result from the return expression. -/
namespace Theseus.Framework.Buffer.Mutable

/-- Recover a natural witness from the signed return already proved by the body. -/
theorem existsReturned {z : Int} {P : Nat → Prop} :
    (∃ i : Nat, z = ↑i ∧ P i) ↔ 0 ≤ z ∧ P z.toNat := by
  constructor
  · rintro ⟨i,rfl,h⟩
    simpa using h
  · rintro ⟨h,r⟩
    exact ⟨_,(Int.toNat_of_nonneg h).symm,r⟩

macro "cpp_run_empty " layout:term:arg : tactic =>
  `(tactic| (
    cpp_scalar_run
    all_goals try apply Scalar.Run.stopped
    all_goals cpp_scalar_run
    all_goals try (simp [$layout:term, Scalar.layoutOf]; omega)))

macro "cpp_empty_body " d:term:arg layout:term:arg result:term:arg : tactic =>
  `(tactic| (
    apply emptyOfBody $d (by decide) (by decide) (by first | exact Or.inl rfl | exact Or.inr rfl)
    intro c x zero valid room
    refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩
    try apply Exists.intro
    apply And.intro
    · cpp_run_empty $layout
      all_goals try exact ⟨_,_,rfl,rfl⟩
    · try refine ⟨by cpp_range_pure, ?_⟩
      simp [outside, Each, $result:term, existsReturned]))

open Lean Elab Command in
elab "cpp_allow_empty " src:ident " as " out:ident : command => do
  let field := fun (n : Name) => mkIdentFrom src (src.getId ++ n)
  let correct := field `correct
  let selected := field `selected
  let layout := field `layout
  let result := field `result
  elabCommand (← `(theorem $out : NullableFor $correct := by
    refine ⟨$correct, ?_⟩
    cpp_empty_body $selected $layout $result))

end Theseus.Framework.Buffer.Mutable
