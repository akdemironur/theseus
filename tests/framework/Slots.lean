import Theseus.Applications.Slots.Selected
import Theseus.Library.RefArray.Methods

/-! Compare types only here. The provider has no import of the original method proofs. -/
open Theseus Library.RefArray

private theorem sameMethods {p : Program} {d : Template} :
    Applications.Slots.Methods p d ↔ Operations p d :=
  ⟨fun h => ⟨h.size,h.slot,h.atRef⟩,fun h => ⟨h.size,h.slot,h.atRef⟩⟩

example : type_of% (@Library.RefArray.operations) :=
  fun h => sameMethods.mp (Applications.Slots.original h)

example {p : Program} (linked : Header.Linked library p) (c : Selection) :
    Operations p c.template := by
  have h := sameMethods.mp (Applications.Slots.implementation linked c)
  cases c <;> exact h

example : ¬ Applications.Slots.Checked library (Applications.Slots.bindingFor .int2).template
    (Applications.Slots.args .tracked2) := by
  intro bad
  have eq := (Applications.Slots.selected .int2).slot.symm.trans bad.slot
  have ids := congrArg (fun fn => fn.params.map Param.id) (Option.some.inj eq)
  exact (by decide : ["this",(Applications.Slots.args .int2).offset] ≠
    ["this",(Applications.Slots.args .tracked2).offset]) ids
