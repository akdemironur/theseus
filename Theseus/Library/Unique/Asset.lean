import Theseus.Library.Unique.Public
import Theseus.Library.Dynamic.Rules
import Theseus.Logic.Transfer

/-! A released allocation retains both permissions. A borrow lends the
integer only. A null handle has neither a pointee nor a free permission. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Holding := Option (Nat × Int)
def targetOf (q : Holding) : Point := q.map Prod.fst

def asset (γ : GName) : Holding → Assertion
  | none => iprop(emp)
  | some (j,x) => iprop(owner γ j (.dynamic false) .int 1 ∗ integer γ ⟨j,0⟩ 0 x)

def Apart (q r : Holding) : Prop :=
  ∀ j, targetOf q = some j → targetOf r ≠ some j

variable {γ : GName} {j : Nat} {x y : Int} {q r : Holding} {m out : Memory}

theorem asset.exclusive :
    asset γ (some (j,x)) ∗ asset γ (some (j,y)) ⊢ False := by
  simp only [asset]
  iintro ⟨⟨O,-⟩,T,-⟩
  iapply owner_exclusive $$ [$O $T]

theorem asset.apart : asset γ q ∗ asset γ r ⊢ ⌜Apart q r⌝ := by
  by_cases ok : Apart q r
  · iintro _; ipureintro; exact ok
  unfold Apart at ok
  simp only [Classical.not_forall,Classical.not_not] at ok
  obtain ⟨j,hq,hr⟩ := ok
  unfold targetOf at hq hr
  obtain ⟨⟨_,x⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨⟨_,y⟩,rfl,eq⟩ := Option.map_eq_some_iff.mp hr
  simp only at eq
  subst_vars
  iintro H
  ihave %bad := asset.exclusive $$ H
  contradiction

theorem asset.borrow :
    asset γ (some (j,x)) ⊢ integer γ ⟨j,0⟩ 0 x ∗
      ∀ y : Int, integer γ ⟨j,0⟩ 0 y -∗ asset γ (some (j,y)) := by
  simp only [asset]
  iintro ⟨O,X⟩
  iframe X
  iintro %w Y
  iframe

theorem asset.fresh (h : Dynamic.Allocated m out false 1 (some [x])) :
    heap γ m ⊢ |==> (heap γ out ∗ asset γ (some (m.blocks.size,x))) := by
  simp only [asset]
  iintro H
  imod h.issue $$ H with ⟨H,O,A⟩
  ihave X := slice.singleton.1 $$ A
  imodintro
  unfold Dynamic.addr
  iframe

theorem asset.dispose {e : Expr} {i : Info} {p : Program}
    (ptrEval : Eval p e m (.ptr ⟨j,0⟩) m) (plain : Dynamic.Simple m j) :
    Expression γ p (.deleteObj i false e) m (asset γ (some (j,x))) (Dynamic.freed m j) := by
  intro k vs
  refine Rule.consequence (Dynamic.delete_rule (g := 0) (xs := [x])
    ptrEval plain (fun _ => rfl) k vs) ?_ ?_
  · simp only [asset,slice,List.length_cons,List.length_nil]
    iintro ⟨O,X⟩; iframe
  · intro _ _ _; iintro H; iexact H

theorem asset.stale (gone : m.blocks[j]? = some none) :
    heap γ m ∗ asset γ (some (j,x)) ⊢ False := by
  simp only [asset]
  iintro ⟨H,O,-⟩
  iapply stale_owner gone $$ [$H $O]

end Theseus.Library.Unique
