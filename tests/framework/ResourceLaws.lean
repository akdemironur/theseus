import Theseus.Framework.ResourceLaws
import Theseus.Applications.Spatial
import Theseus.Applications.ChainOutput

noncomputable section
namespace Theseus.Tests.ResourceLaws
open Framework Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)
variable {γ : GName} {p : Program} {i : Info} {m : Memory} {l r : Expr}
  {a : Addr} {j g k : Nat} {x y : Int} {xs ys : List Int} {F : Assertion}

/-- Split the prefix and then the individual element. The changed
    intermediate model is an entire list, not just the new integer. -/
theorem prefixStore (hit : xs[k]? = some x)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc (advance a k)) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(slice γ (advance a xs.length) g ys ∗ F ∗ slice γ a g xs)
      (fun e out w => iprop(⌜e = .value (.loc (advance a k)) ∧
        m.write (.loc (advance a k)) (.num y) = .ok out ∧ w = []⌝ ∗
        slice γ a g (xs.set k y) ∗ slice γ (advance a xs.length) g ys ∗ F)) := by
  apply ResourceLaw.storeThrough (n := x) (g := g) (mid := slice γ a g)
    (whole := fun zs => iprop(slice γ a g zs ∗ slice γ (advance a xs.length) g ys ∗ F))
    (f := fun z => xs.set k z) rhs lhs
  apply Take.exposeThrough (Q := slice γ a g xs) (A := integer γ (advance a k) g)
    (B := slice γ a g) (f := fun z => xs.set k z) x _ (slice.focus hit)
  iintro ⟨T,H,S⟩
  iframe S
  iintro %z Z
  iframe

theorem pointeeStore {s : Unique.Site}
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc ⟨j,0⟩) m) :
    Expression γ p (.binary i "=" l r) m
      iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (fun e out w => iprop(Unique.asset γ (some (j,y)) ∗ F ∗
        ⌜e = .value (.loc ⟨j,0⟩) ∧ m.write (.loc ⟨j,0⟩) (.num y) = .ok out ∧ w = []⌝ ∗
        Unique.handle γ s (some j))) := by
  let whole := fun q => iprop(Unique.asset γ q ∗ F ∗ Unique.handle γ s (some j))
  have expose : Take iprop(Unique.handle γ s (some j) ∗ F ∗ Unique.asset γ (some (j,x)))
      (integer γ ⟨j,0⟩ 0 x)
      iprop((∀ q, Unique.asset γ q -∗ whole q) ∗
        (∀ z : Int, integer γ ⟨j,0⟩ 0 z -∗ Unique.asset γ (some (j,z)))) := by
    apply Take.exposeThrough (Q := Unique.asset γ (some (j,x))) (A := integer γ ⟨j,0⟩ 0)
      (B := Unique.asset γ) (f := fun z => some (j,z)) x _ Unique.asset.borrow
    iintro ⟨H,E,V⟩
    iframe V
    iintro %q U
    unfold whole
    iframe
  intro k vs
  apply Rule.consequence (ResourceLaw.storeThrough (i := i) (mid := Unique.asset γ)
    (whole := whole) (f := fun z => some (j,z)) rhs lhs expose k vs) (.rfl)
  intro e out w
  unfold whole
  iintro ⟨D,A,E,H⟩
  iframe

section
open IntList
variable {s : IntList.Site} {n : Node} {tail : List Node} {out : Memory}

/-- The pop effect releases the old payload's physical block. Even if
    an old return implication were available, its input is now stale. -/
theorem retired (h : Effect m out s (n::tail) (.pop a g x)) :
    heap γ out ∗ representation γ s (n::tail) ⊢ False := by
  have dead := h.freed n.data.block (by change n.owns n.data.block; simp [Node.owns,Node.data])
  iintro ⟨W,R⟩
  ihave ⟨D,-⟩ := Applications.Spatial.payload $$ R
  iapply Indexed.stale dead $$ [$W $D]

theorem retiredWand (h : Effect m out s (n::tail) (.pop a g x)) :
    heap γ out ∗ (∀ z : Int, integer γ n.data 0 z -∗
      representation γ s ({n with value := z}::tail)) ∗ integer γ n.data 0 n.value ⊢ False := by
  iintro ⟨W,K,V⟩
  ihave R := K $$ %n.value V
  iapply retired h $$ [$W $R]

theorem framedPop {k : Code} {vs : Stack} (linked : Header.Linked library p)
    (ordinary : Object.Ordinary k) (live : concrete.live m s (n::tail))
    (apart : ¬footprint s (n::tail) a.block) (room : m.blocks.size + 2 ≤ 2^31) :
    Invocation γ p popName [.ptr s.loc,.loc a] m
      iprop(F ∗ representation γ s (n::tail) ∗ integer γ a g x) k vs
      (fun e u w => iprop(⌜iprop(heap γ u ∗ representation γ s (n::tail) ⊢ False)⌝ ∗
        post concrete γ m s (n::tail) (.pop a g x) e u w ∗ F)) := by
  intro info order stack args
  apply Take.rule (Applications.Nodes.pop linked a g x γ m s (n::tail) k vs
    ordinary live apart room info order stack args) (Take.last F (Take.self _))
  intro e u w
  unfold post
  iintro ⟨⟨%done,T⟩,H⟩
  iframe T H
  ipureintro
  exact ⟨retired done.2.2.2,done⟩

end

section
variable {A : Int → Assertion} {P Q : Assertion}

theorem keepOnlyPersistent [Persistent P] (h : Take Q P F) :
    Take Q P iprop(P ∗ F) := h.repeatable

theorem openKnown : Take iprop((∃ z, ⌜z = x⌝ ∗ A z) ∗ F) (A x) F := by
  apply Take.openFixed (A := fun z => iprop(⌜z = x⌝ ∗ A z))
    (Take.first (Take.self _) F)
  intro z
  unfold Take
  exact sep_assoc.mp.trans (Take.pureLeft (fun eq => by rw [eq]))

theorem exclusiveCell :
    Take (integer γ a g x) (integer γ a g x) iprop(emp) := by
  fail_if_success
    have : Take (integer γ a g x) (integer γ a g x) (integer γ a g x) :=
      Take.keep _
  fail_if_success
    have : Take (integer γ a g x) (integer γ a (g+1) x) iprop(emp) := by cpp_spatial
  fail_if_success
    have : Take (integer γ a g x) iprop(⌜g + 1 ≤ g⌝) (integer γ a g x) := by
      solve | cpp_spatial
  exact Take.self _

theorem scopedWitness : Take iprop(∃ z, A z) iprop(∃ z, A z) iprop(emp) := by
  fail_if_success
    have : Take iprop(∃ z, A z) (A 0) iprop(emp) := by cpp_spatial
  fail_if_success
    have : Take iprop(∃ z, A z) (A 0) iprop(emp) := by
      apply Take.openFixed (A := A) (Take.self _)
      intro z
      exact Take.first (Take.self _) _
  exact Take.self _

theorem rejectReuse :
    Take iprop((∀ z : Int, A z -∗ A (z+1)) ∗ A x ∗ A y) (A (x+1)) (A y) := by
  fail_if_success
    have : Take iprop((∀ z : Int, A z -∗ A (z+1)) ∗ A x ∗ A y)
        iprop(A (x+1) ∗ A (y+1)) iprop(emp) := by cpp_spatial
  fail_if_success
    have : Take iprop(A x ∗ A y) (A (x+1)) (A y) := by cpp_spatial
  cpp_spatial

theorem sliceReturn :
    integer γ (advance a k) g y ∗
      ((∀ zs : List Int, slice γ a g zs -∗ slice γ a g zs ∗ F) ∗
        (∀ z : Int, integer γ (advance a k) g z -∗ slice γ a g (xs.set k z))) ⊢
    slice γ a g (xs.set k y) ∗ F := by
  cpp_spatial

theorem assetReturn {s : Unique.Site} :
    integer γ ⟨j,0⟩ 0 y ∗
      ((∀ q : Unique.Holding, Unique.asset γ q -∗ Unique.asset γ q ∗ Unique.handle γ s (some j)) ∗
        (∀ z : Int, integer γ ⟨j,0⟩ 0 z -∗ Unique.asset γ (some (j,z)))) ⊢
    Unique.asset γ (some (j,y)) ∗ Unique.handle γ s (some j) := by
  cpp_spatial

end
end Theseus.Tests.ResourceLaws
