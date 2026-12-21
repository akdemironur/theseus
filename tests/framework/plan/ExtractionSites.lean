import Theseus.Framework.SpatialPlan
import Theseus.Library.Unique.Record

/-! Fixed target judgments. Only the structural routing argument
    changes between the direct and certificate implementations. -/
namespace Theseus.Tests.Extraction
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

structure Routes : Prop where
  third : ∀ A F B : Assertion, Take iprop(A ∗ F ∗ B) B iprop(A ∗ F)
  both : ∀ A F B : Assertion, Take iprop(A ∗ F ∗ B) iprop(B ∗ A) F
  swapFrame : ∀ A F B : Assertion, Take iprop((B ∗ A) ∗ F) B iprop(F ∗ A)

theorem direct : Routes := by
  have last (A F B : Assertion) : Take iprop(A ∗ F ∗ B) B iprop(A ∗ F) :=
    Take.right A (Take.last F (Take.self B))
  refine ⟨last,fun A F B => (last A F B).pair (Take.first (Take.self A) F),?_⟩
  intro A F B
  exact (Take.left (Take.first (Take.self B) A) F).use (sep_mono_right sep_comm.mp)

/-- The return wand has to consume the *new* cell. This step sits
    outside structural selection and invokes the actual BI rule. -/
theorem putBack (P A F : Assertion) (X Y : Int → Assertion) (y : Int) :
    (P ∗ X y) ∗ (∀ n, X n -∗ Y n) ∗ A ∗ F ⊢ Y y ∗ P ∗ A ∗ F :=
  Take.restore (Φ := fun n => iprop(X n -∗ Y n)) y rfl
    (Take.right _ (Take.first (Take.self _) _))
    (Take.left (Take.last _ (Take.self _)) _)

variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a : Addr} {j g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

theorem Routes.prefixStore (routes : Routes) (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) := by
  apply ResourceLaw.applyStore rhs lhs ((routes.third _ _ _).focus (slice.focus atIndex))
  intro e out w
  exact (putBack _ _ _ (integer γ (advance a k) g)
    (fun z => slice γ a g (xs.set k z)) y).trans sep_left_comm.mp

theorem Routes.pointeeStore (routes : Routes) {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) := by
  apply ResourceLaw.applyStore rhs lhs ((routes.third _ _ _).focus Unique.asset.borrow)
  intro e out w
  exact (putBack _ _ _ (integer γ ⟨j,0⟩ 0)
    (fun z => Unique.asset γ (some (j,z))) y).trans
    (sep_mono_right ((sep_mono_right sep_comm.mp).trans sep_left_comm.mp))

theorem Routes.restoreRange (routes : Routes) :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) :=
  ((routes.both _ F _).after (slice.join xs ys)).use sep_comm.mp

theorem Routes.lendRange (routes : Routes) :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys :=
  (sep_mono_left (slice.split xs ys)).trans (routes.swapFrame _ F _)

end Theseus.Tests.Extraction
