import Theseus.Framework.Reconstruction
import tests.framework.plan.ExtractionSites
import tests.framework.plan.RecipeControls

namespace Theseus.Tests.Extraction.Planned
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a : Addr} {j g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) := by
  cpp_reconstruct against (Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)))
  | [] 2 =>
    refine ResourceLaw.applyStore rhs lhs
      (Take.focus (F := iprop(slice γ (advance a xs.length) g ys ∗ F))
        (Q := slice γ a g xs) ?_ (slice.focus atIndex)) ?_
  | [0] 0 => exact Take.right _ (Take.last _ (Take.self _))
  | [1] 0 =>
    intro e out w
    exact (putBack _ _ _ (integer γ (advance a k) g)
      (fun z => slice γ a g (xs.set k z)) y).trans sep_left_comm.mp

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) := by
  cpp_reconstruct against (Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))))
  | [] 2 =>
    refine ResourceLaw.applyStore rhs lhs
      (Take.focus (F := iprop(Unique.handle γ s (some j) ∗ F))
        (Q := Unique.asset γ (some (j,x))) ?_ Unique.asset.borrow) ?_
  | [0] 0 => exact Take.right _ (Take.last _ (Take.self _))
  | [1] by_hand
  intro e out w
  exact (putBack _ _ _ (integer γ ⟨j,0⟩ 0)
    (fun z => Unique.asset γ (some (j,z))) y).trans
    (sep_mono_right ((sep_mono_right sep_comm.mp).trans sep_left_comm.mp))

theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) := by
  check_recipe_rollback
    cpp_reconstruct against
      (slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢ F ∗ slice γ a (g+1) (xs ++ ys))
    | [] by_hand
  check_recipe_rollback
    cpp_reconstruct against
      (slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢ F ∗ slice γ a g (xs ++ ys))
    | [] 2 =>
      refine Take.use (Take.after (F := F) (R := slice γ a g (xs ++ ys)) ?_ (slice.join xs ys)) ?_
    | [0] 0 =>
      exact (Take.right _ (Take.last _ (Take.self _))).pair (Take.first (Take.self _) _)
    | [1] 0 => exact sep_emp.mp
  cpp_reconstruct against
    (slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢ F ∗ slice γ a g (xs ++ ys))
  | [] 2 =>
    refine Take.use (Take.after (F := F) (R := slice γ a g (xs ++ ys)) ?_ (slice.join xs ys)) ?_
  | [0] 0 =>
    exact (Take.right _ (Take.last _ (Take.self _))).pair (Take.first (Take.self _) _)
  | [1] 0 => exact sep_comm.mp

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys := by
  cpp_reconstruct against
    (slice γ a g (xs ++ ys) ∗ F ⊢ slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys)
  | [] 1 => refine (sep_mono_left (slice.split xs ys)).trans ?_
  | [0] 0 =>
    exact (Take.left (Take.first (Take.self _) _) _).use (sep_mono_right sep_comm.mp)

end Theseus.Tests.Extraction.Planned
