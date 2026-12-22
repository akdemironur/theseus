import Spec

namespace App
open Theseus Theseus.Framework Theseus.Logic

theorem result : Claim program := by
  refine Unary.implement (ret := .int) rfl rfl (by decide) ?_
  intro x _ _ m a _ _
  exact Eval.lit

theorem witness (i : Info) (k : Code) (vs : Stack) :
    ∃ m, Unary.Preserves {} m 1 ∧
      To program (.live (.invoke i symbol [0] :: k) (.num 42 :: vs) {})
        (.live k (.num 7 :: vs) m) :=
  result 42 (by unfold Fits; decide) trivial {} rfl (by decide) (by decide) i k vs

end App
