import Theseus.Framework.NormalizeMeasure
import Theseus.Framework.SpatialMode

/-! Three proofs of the same store, restoration, lending and boundary
obligations. The arithmetic stage must recover both address projections
and the exact length for a subsequent restoration. -/
namespace Theseus.Tests.Normalization.Borrow
open Framework Framework.Normalize Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a : Addr} {g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

attribute [local cpp_resource] slice.focus

structure Adjacent (γ : GName) (a : Addr) (g : Nat) (xs ys : List Int) (F : Assertion) : Prop where
  write : ∀ {p : Program} {i : Info} {m : Memory} {l r : Expr} {k : Nat} {x y : Int},
    xs[k]? = some x → Eval p r m (.num y) m → Eval p l m (.loc (advance a k)) m →
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F))
  join : slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
    F ∗ slice γ a g (xs ++ ys)
  split : slice γ a g (xs ++ ys) ∗ F ⊢
    slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys
  boundary : ∀ k y, (xs.set k y).length = xs.length ∧
    (advance a (xs.set k y).length).block = a.block ∧
    (advance a (xs.set k y).length).index + ys.length = a.index + (xs ++ ys).length

theorem reduction : Adjacent γ a g xs ys F := by
  cpp_count_terms =>
    refine ⟨?_,?_,?_,?_⟩
    · intro p i m l r k x y atIndex rhs lhs
      cpp_store_int rhs at lhs
    · cpp_spatial [@slice.join]
    · cpp_spatial [@slice.split]
    · intro k y
      simp only [advance,List.length_set,List.length_append,Nat.add_assoc,and_self]

theorem shared : Adjacent γ a g xs ys F := by
  cpp_share_terms =>
    refine ⟨?_,?_,?_,?_⟩
    · intro p i m l r k x y atIndex rhs lhs
      cpp_store_int rhs at lhs
    · cpp_spatial [@slice.join]
    · cpp_spatial [@slice.split]
    · intro k y
      simp only [advance,List.length_set,List.length_append,Nat.add_assoc,and_self]

theorem staged : Adjacent γ a g xs ys F := by
  cpp_share_terms =>
    refine ⟨?_,?_,?_,?_⟩
    · intro p i m l r k x y atIndex rhs lhs
      cpp_store_int rhs at lhs
    · cpp_spatial [@slice.join]
    · cpp_spatial [@slice.split]
    · intro k y
      have len : (xs.set k y).length = xs.length := Measure.sound (.change xs k y)
      have total : (xs ++ ys).length = xs.length + ys.length := Measure.sound (.total xs ys)
      refine ⟨len,Measure.sound (.block a (xs.set k y).length),?_⟩
      rw [len,total,← Nat.add_assoc]
      exact congrArg (· + ys.length) (Measure.sound (.offset a xs.length))

theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) :=
  staged.write atIndex rhs lhs

theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) := staged.join

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys := staged.split

theorem restoreUpdated :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g (xs.set k y) ⊢
      F ∗ slice γ a g (xs.set k y ++ ys) := by
  have chunk := restoreRange (γ := γ) (a := a) (g := g) (xs := xs.set k y) (ys := ys) (F := F)
  rw [((staged (γ := γ) (a := a) (g := g) (xs := xs) (ys := ys) (F := F)).boundary k y).1]
    at chunk
  exact chunk

end Theseus.Tests.Normalization.Borrow
