import GuardMove
import GuardPop

/-! The skipped branch has no charge or write. A successful pop
    consumes every block of the head while the output remains writable. -/
noncomputable section
open Theseus Library Framework Framework.Automatic Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace GuardMove
open Unique Applications.Owning

theorem rejectCharged {V : Unique.View} {p : Program} {xs ys : List Item}
    {stop : Bool} {f : Expr} {n : Nat} {v : Value} :
    ¬Right (interface V) p xs n stop f stop v ys 1 :=
  fun charged => Nat.one_ne_zero (noChargedSkip charged).1

theorem rejectCopy {γ : GName} {j : Nat} {x : Int} :
    asset γ (some (j,x)) ∗ asset γ (some (j,x)) ⊢ False := by
  fail_if_success
    have : Take (asset γ (some (j,x))) (asset γ (some (j,x))) (asset γ (some (j,x))) := by
      cpp_reserve
  exact asset.exclusive

#print axioms rejectCharged
#print axioms rejectCopy
end GuardMove

namespace GuardPop
open IntList Applications.Lists
variable {V : IntList.View} {m out : Memory} {s : Site} {a : Node} {xs : List Node}
  {γ : GName} {j : Nat} {old x : Int} {F : Assertion}

theorem unchanged {p : Program} {us ws : List Binding} {n d : Nat}
    {stop : Bool} {f : Expr} {v : Value}
    (skip : Right (table V).book p us n stop f stop v ws d) :
    d = 0 ∧ ws = us ∧ v = boolean stop := by
  cases stop <;> cases skip <;> exact ⟨rfl,rfl,rfl⟩

theorem consumed (change : Effect m out s (a::xs) (popped j old)) :
    out.blocks.size = m.blocks.size + 2 ∧
    (∀ b, a.owns b → out.blocks[b]? = some none) ∧ ¬V.live out s (a::xs) := by
  refine ⟨change.size,change.freed,?_⟩
  intro stale
  have head : a.owns a.root := ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  obtain ⟨b,live⟩ := V.present stale (.inr (inside_cons.mpr (.inl head)))
  cases live.symm.trans (change.freed a.root head)

theorem noReturn (change : Effect m out s (a::xs) (popped j old)) (R : Int → Assertion) :
    heap γ out ∗ (∀ y, integer γ a.data 0 y -∗ R y) ∗ integer γ a.data 0 x ⊢ False := by
  have dead := change.freed a.data.block (by change a.owns a.data.block; simp [Node.owns,Node.data])
  iintro ⟨W,-,X⟩
  iapply Indexed.stale dead $$ [$W $X]

theorem outputOnlyOnce :
    integer γ ⟨j,0⟩ 0 x ∗ (∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
      (∀ y, output γ j y -∗ inventoryAt γ j F y) ⊢ inventoryAt γ j F x := by
  fail_if_success
    have : integer γ ⟨j,0⟩ 0 x ∗ (∀ y, output γ j y -∗ inventoryAt γ j F y) ⊢
        inventoryAt γ j F x := by cpp_reserve
  fail_if_success
    have : integer γ ⟨j,0⟩ 0 x ∗ (∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ⊢
        inventoryAt γ j F x := by cpp_reserve
  fail_if_success
    have : integer γ ⟨j,0⟩ 0 x ∗ (∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
        (∀ y, output γ j y -∗ inventoryAt γ j F y) ⊢ inventoryAt γ j F x ∗ output γ j x := by
      cpp_reserve
  cpp_reserve

#print axioms unchanged
#print axioms consumed
#print axioms noReturn
#print axioms outputOnlyOnce
end GuardPop
