import tests.framework.plan.ExtractionReplay

namespace Theseus.Tests.Extraction
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)
variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a : Addr} {j g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

namespace Eager

theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) :=
  direct.prefixStore atIndex rhs lhs

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) :=
  direct.pointeeStore rhs lhs

theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) :=
  direct.restoreRange

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys :=
  direct.lendRange

end Eager

namespace Replay

theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) :=
  checked.prefixStore atIndex rhs lhs

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) :=
  checked.pointeeStore rhs lhs

theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) :=
  checked.restoreRange

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys :=
  checked.lendRange

end Replay

end Theseus.Tests.Extraction
