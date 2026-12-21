import Theseus.Framework.EmptyMode

/-! Optional null-at-zero check for a compiled provider. The residual
    signed arithmetic goal is discharged only after evaluating the entry
    and the trailing return under the empty input assumption. -/
namespace Theseus.Framework.Buffer.Mutable
open Lean Elab Command

elab "cpp_region_empty " src:ident " as " out:ident : command => do
  let field := fun (n : Name) => mkIdentFrom src (src.getId ++ n)
  let correct := field `correct
  let selected := field `selected
  let layout := field `layout
  let result := field `result
  elabCommand (← `(theorem $out : NullableFor $correct := by
    refine ⟨$correct, ?_⟩
    apply emptyOfBody $selected (by decide) (by decide) (by first | exact Or.inl rfl | exact Or.inr rfl)
    intro c x zero valid room
    refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩
    try apply Exists.intro
    apply And.intro
    · cpp_run_empty $layout
      all_goals try exact ⟨_,_,rfl,rfl⟩
    · try refine ⟨by cpp_range_pure, ?_⟩
      simp [outside, Each, $result:term, existsReturned] <;> omega))

end Theseus.Framework.Buffer.Mutable
