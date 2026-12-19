import Theseus.Framework.SpatialMode
import Theseus.Library.Unique.Record
import Theseus.Library.IntList.Ownership

/-! Representation-specific laws live beside their uses. The matcher
    and source-level update rules import neither representation. -/
namespace Theseus.Applications.Spatial
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a b : Addr} {j g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

section
attribute [local cpp_resource] slice.focus

/-- The suffix and its caller-supplied frame keep every permission,
    including when the two slices contain equal values. -/
theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) := by
  cpp_store_int rhs at lhs

/-- Split two adjacent borrows then fold them back in address order. -/
theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) := by
  cpp_spatial [@slice.join]

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys := by
  cpp_spatial [@slice.split]

end

section
attribute [local cpp_resource] Unique.asset.borrow

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) := by
  cpp_store_int rhs at lhs

end

section
open IntList
variable {s : IntList.Site} {n : Node} {tail : List Node}

/-- Lending a field retains the root, link, rest of the chain and all
    allocation tickets in the return obligation. -/
theorem payload :
    representation γ s (n :: tail) ⊢ integer γ n.data 0 n.value ∗
    ∀ z : Int, integer γ n.data 0 z -∗ representation γ s ({n with value := z} :: tail) := by
  simp only [representation,chain,node,tickets,integer,cell,top,Node.loc,Node.data,Node.next]
  iintro ⟨C,⟨A,B,V,N,L,E⟩,T⟩
  iframe V
  iintro %z D
  iframe

attribute [local cpp_resource] payload

theorem headStore (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc n.data) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(F ∗ representation γ s (n :: tail))
      (fun e out w => iprop(⌜e = .value (.loc n.data) ∧ m.write (.loc n.data) (.num y) = .ok out ∧
        w = []⌝ ∗ representation γ s ({n with value := y} :: tail) ∗ F)) := by
  cpp_store_int rhs at lhs

end
end Theseus.Applications.Spatial
