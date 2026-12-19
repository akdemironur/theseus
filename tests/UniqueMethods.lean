import Theseus.Library.Unique.MoveMethods
import Theseus.Library.Unique.Methods
import Theseus.Library.Unique.Apply
import Theseus.Library.Unique.Links

open Theseus Theseus.Logic Theseus.Library.Unique Iris Iris.BI
noncomputable section
local bi (IProp CppGF)

example : Get programA concrete := get_spec linkA
example : Release programB concrete := release_spec linkB
example : Reset programB concrete := reset_spec linkB
example : Assign programB concrete := assign_spec linkB
example : SelfAssign programB concrete := self_spec linkB

variable {γ : GName} {s : Site} {j : Nat} {x y : Int} {V : View}

-- A reset from the currently owned pointer cannot satisfy its precondition.
example : V.own γ s (some (j,x)) ∗ asset γ (some (j,y)) ⊢ False := by
  unfold View.own
  iintro ⟨⟨-,A⟩,B⟩
  iapply asset.exclusive $$ [$A $B]

-- A scoped borrow can update the value without giving away the right to free.
example : V.own γ s (some (j,x)) ⊢ Indexed.integer γ ⟨j,0⟩ 0 x ∗
    (Indexed.integer γ ⟨j,0⟩ 0 y -∗ V.own γ s (some (j,y))) := by
  iintro H
  ihave ⟨R,X,K⟩ := V.borrow γ s j x $$ H
  iframe X
  iintro Y
  iapply K $$ %y R Y
