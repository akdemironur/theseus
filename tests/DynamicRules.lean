import Theseus.Library.Dynamic.Rules

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Dynamic Iris Iris.BI
local bi (IProp CppGF)

private def m : Memory := {}
private def i : Info := ⟨.ptr .int,.prvalue,"test"⟩
private def len (n : Int) := Expr.lit ⟨.int,.prvalue,"test"⟩ n

variable {γ : GName} {p : Program} {k : Code} {vs : Stack}

example : Expression γ p (.newObj i none none) m iprop(emp) (published γ m false 1 none) :=
  new_scalar_uninit_rule rfl (by decide) rfl (by decide)

example : Expression γ p (.newObj i none (some (len 8))) m iprop(emp)
    (published γ m false 1 (some [8])) :=
  new_scalar_rule rfl Eval.lit (by decide) rfl (by decide)

example : Rule γ p (.live (.eval (.newObj i (some (len 0)) none) :: .drop :: k) vs m)
    m iprop(emp) (.drop :: k) vs (published γ m true 0 none) :=
  new_uninit_rule rfl Eval.lit (by decide) rfl (by decide) (by decide) (by intro a r h; cases h)

-- A zero-length borrow owns no cells and cannot deallocate the storage.
private def empty := install m (array 0 [])
private theorem empty_allocated : Allocated m empty true 0 (some []) :=
  array_allocated (xs := []) (by decide) (by decide) rfl

example : ¬ ∀ γ, iprop(heap γ empty ∗ slice γ (addr m) 0 [] ⊢
    |==> heap γ (released empty m.blocks.size)) := empty_allocated.borrow_cannot_delete

example {e : Expr} (ptr : Eval p e empty (.ptr (addr m)) empty) :
    Expression γ p (.deleteObj i true e) empty
      iprop(owner γ m.blocks.size (.dynamic true) .int 0 ∗ slice γ (addr m) 0 [])
      (freed empty m.blocks.size) :=
  delete_rule (xs := []) ptr empty_allocated.simple (by simp)

-- Reclamation consumes both a written slot and an untouched slot.
example {e : Expr} {out : Memory} {j : Nat} (ptr : Eval p e out (.ptr ⟨j,0⟩) out)
    (h : Simple out j) :
    Expression γ p (.deleteObj i true e) out
      iprop(owner γ j (.dynamic true) .int 2 ∗ region γ ⟨j,0⟩ 0 .int [.num 9,.uninit])
      (freed out j) :=
  delete_region_rule (slots := [.num 9,.uninit]) ptr h (by simp)

example : heap γ (released empty m.blocks.size) ∗
    owner γ m.blocks.size (.dynamic true) .int 0 ⊢ False := stale_owner rfl

example (n : Nat) : owner γ n (.dynamic false) .int 1 ∗ owner γ n (.dynamic true) .int 1 ⊢
    False := owner_exclusive

example (form : Bool) : Expression γ p (.deleteObj i form (.cast i "NullToPointer" (len 0)))
    m iprop(emp) (fun exit out events => iprop(⌜exit = .value .unit ∧ out = m ∧ events = []⌝)) :=
  delete_null_rule (Eval.cast Eval.lit (by decide) rfl)
