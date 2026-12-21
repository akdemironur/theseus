import Theseus.Framework.SpatialPlan
import Theseus.Library.Unique.Record

namespace Theseus.Tests.SpatialPlan
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {a b : Addr} {g i j k : Nat} {x y : Int}
  {xs ys : List Int} {F P Q R : Assertion} {p : Program} {m : Memory}
  {info : Info} {l r : Expr}

set_option theseus.traceSpatial true

-- An arbitrary existential request must not strand the rigid cell.
theorem reserveBorrow :
    integer γ a g x ∗ integer γ b g x ⊢
      (∃ p : Addr, integer γ p g x) ∗ integer γ a g x := by
  fail_if_success cpp_spatial
  cpp_ordered

theorem reserveOwner :
    Unique.asset γ (some (j,x)) ∗ Unique.asset γ (some (k,x)) ⊢
      (∃ p : Nat, Unique.asset γ (some (p,x))) ∗ Unique.asset γ (some (j,x)) := by
  fail_if_success cpp_spatial
  cpp_reserve

theorem nested :
    integer γ a g x ∗ integer γ b g x ∗ F ⊢
      ((∃ p : Addr, integer γ p g x) ∗ F) ∗ integer γ a g x := by
  cpp_ordered

-- Three equal-size candidate sets. A local choice leaves only one
-- witness for both remaining requests. Retry must undo the first one.
theorem retryBorrow :
    integer γ ⟨j,0⟩ g x ∗ integer γ ⟨k,0⟩ g x ∗ integer γ ⟨j,1⟩ g y ⊢
      (∃ p : Addr, integer γ p g x) ∗
      (∃ o : Nat, ∃ z : Int, integer γ ⟨j,o⟩ g z) ∗
      (∃ o : Nat, ∃ z : Int, integer γ ⟨j,o⟩ g z) := by
  fail_if_success cpp_ordered
  cpp_reserve

theorem retryOwner :
    Unique.asset γ (some (j.succ,x)) ∗ Unique.asset γ (some (i,x)) ∗
      Unique.asset γ (some (k.succ,y)) ⊢
      (∃ p : Nat, Unique.asset γ (some (p,x))) ∗
      (∃ p : Nat, ∃ z : Int, Unique.asset γ (some (p.succ,z))) ∗
      (∃ p : Nat, ∃ z : Int, Unique.asset γ (some (p.succ,z))) := by
  fail_if_success cpp_ordered
  cpp_reserve

theorem exactRemainder : Take iprop(F ∗ P ∗ P) iprop(P ∗ P) F := by
  cpp_reserve

theorem closedPackage (A : Int → Assertion) :
    (∃ z, A z) ∗ F ⊢ F ∗ (∃ z, A z) := by
  cpp_reserve

theorem openPackage (A : Int → Assertion) :
    Take iprop((∃ z, ⌜z = x⌝ ∗ A z) ∗ F) (A x) F := by
  cpp_unpack
  cpp_unpack
  subst_vars
  cpp_reserve

theorem restoreRange :
    slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs ⊢
      F ∗ slice γ a g (xs ++ ys) := by
  cpp_reserve [@slice.join]

theorem lendRange :
    slice γ a g (xs ++ ys) ∗ F ⊢
      slice γ a g xs ∗ F ∗ slice γ (advance a xs.length) g ys := by
  cpp_reserve [@slice.split]

section
attribute [local cpp_resource] slice.focus

theorem borrow (hit : xs[i]? = some x) : Take iprop(F ∗ slice γ a g xs)
    (integer γ (advance a i) g x)
    iprop((∀ z : Int, integer γ (advance a i) g z -∗ slice γ a g (xs.set i z)) ∗ F) := by
  cpp_resources
  cpp_reserve

end

theorem owned : Take iprop(Unique.asset γ (some (j,x)) ∗ F)
    (integer γ ⟨j,0⟩ 0 x)
    iprop((∀ z : Int, integer γ ⟨j,0⟩ 0 z -∗ Unique.asset γ (some (j,z))) ∗ F) := by
  cpp_reserve [@Unique.asset.borrow]

theorem prefixStore (atIndex : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary info "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) := by
  fail_if_success cpp_reserve_store rhs at lhs
  fail_if_success
    set_option theseus.spatialAttempts 5 in
      cpp_reserve_store rhs at lhs [@slice.focus]
  cpp_reserve_store rhs at lhs [@slice.focus]

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary info "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) := by
  fail_if_success cpp_reserve_store rhs at lhs
  cpp_ordered_store rhs at lhs [@Unique.asset.borrow]

theorem twoReturns (A : Int → Assertion) (B C : List Int → Assertion) (f : Int → List Int) :
    (∀ b, B b -∗ C b) ∗ A y ∗ (∀ z, A z -∗ B (f z)) ∗ F ⊢ F ∗ C (f y) := by
  cpp_reserve

theorem canDuplicate [Persistent P] : P ∗ F ⊢ P ∗ P ∗ F := by
  cpp_reserve

theorem reuseAfterFailedAlternatives (p : P ⊢ Q) (_q : Q ⊢ P) (r : R ⊢ P) :
    integer γ a g x ∗ R ⊢ Q ∗ integer γ a g x := by
  fail_if_success cpp_reserve [p,_q]
  cpp_reserve [p,_q,r]

theorem linear (p : P ⊢ P ∗ P) : P ⊢ P ∗ P := by
  fail_if_success cpp_reserve
  exact p

theorem noDrop (p : P ∗ F ⊢ F) : P ∗ F ⊢ F := by
  fail_if_success cpp_reserve
  exact p

theorem aliasProof (eq : a = b) : integer γ a g x ⊢ integer γ b g x := by
  fail_if_success cpp_reserve
  subst b
  cpp_reserve

theorem stale (p : integer γ a g x ⊢ integer γ a (g+1) x) :
    integer γ a g x ⊢ integer γ a (g+1) x := by
  fail_if_success cpp_reserve
  cpp_reserve [p]

theorem missingRestore (p : integer γ ⟨j,0⟩ 0 x ⊢ Unique.asset γ (some (j,x))) :
    integer γ ⟨j,0⟩ 0 x ⊢ Unique.asset γ (some (j,x)) := by
  fail_if_success cpp_reserve
  exact p

theorem frameMismatch (eq : F = iprop(emp)) : Take (integer γ a g x) (integer γ a g x) F := by
  fail_if_success cpp_reserve
  subst F
  cpp_reserve

theorem noDoubleReturn (A : Int → Assertion)
    (p : (∀ z, A z -∗ Q) ∗ A y ⊢ Q ∗ Q) : (∀ z, A z -∗ Q) ∗ A y ⊢ Q ∗ Q := by
  fail_if_success cpp_reserve
  exact p

theorem noEscape (A : Int → Assertion) (h : Take iprop((∃ z, A z) ∗ P) P (A x)) :
    Take iprop((∃ z, A z) ∗ P) P (A x) := by
  fail_if_success
    cpp_unpack
    cpp_reserve
  exact h

set_option theseus.spatialAttempts 0 in
theorem exhausted : Take P P iprop(emp) := by
  fail_if_success cpp_reserve
  exact Take.self P

#print axioms reserveBorrow
#print axioms reserveOwner
#print axioms nested
#print axioms retryBorrow
#print axioms retryOwner
#print axioms exactRemainder
#print axioms closedPackage
#print axioms openPackage
#print axioms restoreRange
#print axioms lendRange
#print axioms borrow
#print axioms owned
#print axioms prefixStore
#print axioms pointeeStore
#print axioms twoReturns
#print axioms canDuplicate
#print axioms reuseAfterFailedAlternatives
#print axioms linear
#print axioms noDrop
#print axioms aliasProof
#print axioms stale
#print axioms missingRestore
#print axioms frameMismatch
#print axioms noDoubleReturn
#print axioms noEscape
#print axioms exhausted

end Theseus.Tests.SpatialPlan
