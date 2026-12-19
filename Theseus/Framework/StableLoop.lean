import Theseus.Logic.StableRules

/-! Rank and all-path progress for a destructive traversal with a fixed
    dynamic storage inventory. The block can retire automatic locals. -/
namespace Theseus.Framework.While
open Logic

variable {α : Type} {p : Program} {e : Expr} {body : Stmt} {m out : Memory}

theorem stable {xs : List α} (I : List α → Memory → Prop) (start : I xs m)
    (guard : ∀ ys u, I ys u → Stable.Eval p e u (boolean (!ys.isEmpty)) u)
    (step : ∀ y ys u, I (y::ys) u → ∃ v, I ys v ∧ Stable.Exec p body u v)
    (exit : ∀ u, I [] u → u = out) :
    Stable.Exec p (.loop e body .skip true) m out := by
  intro k vs
  refine Stable.step (rest := loopTest e body .skip ++ k) (ws := vs) rfl rfl ?_
  induction xs generalizing m with
  | nil =>
    refine ((guard _ _ start) _ _).trans ((Stable.choose (b := false) rfl).trans ?_)
    rw [exit _ start]
    exact .refl
  | cons y ys ih =>
    refine ((guard _ _ start) _ _).trans ((Stable.choose (b := true) rfl).trans ?_)
    obtain ⟨v,h,run⟩ := step y ys m start
    refine (run _ _).trans ?_
    refine Stable.step (rest := .exec .skip :: (loopTest e body .skip ++ k)) (ws := vs) rfl rfl ?_
    exact (Stable.Exec.skip _ _).trans (ih h)

end Theseus.Framework.While
