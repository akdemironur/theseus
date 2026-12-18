import Theseus.LocalTarget
import Theseus.ClassStorage

namespace Theseus.Memory

/-- [expr.type]/1, [dcl.init.ref]/2, [basic.life]/6–8. A class lvalue
    can use exactly the complete object to which it is bound. The slot
    still belongs to the original automatic declaration. -/
inductive ClassTarget (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | bound : m.lookup id = .ok (.loc key.addr) → ClassSlot p m key.id name key →
      ClassTarget p m id name key

def classTarget? (m : Memory) (p : Program) (id name : String) : Option ClassKey := do
  let owner ← m.localOwner? id
  m.classSlot? p owner name

theorem ClassSlot.target {id name : String} (h : ClassSlot p m id name key) :
    ClassTarget p m id name key := by
  have slot := h
  cases h with
  | localSlot hx => exact .bound hx slot

/-- The executable checks a canonical owner first. The rule above
    requires only the source coordinate and a checked complete slot. -/
theorem classTarget_iff {id name : String} :
    ClassTarget p m id name key ↔ m.classTarget? p id name = some key := by
  constructor
  · rintro ⟨hx, slot⟩
    have target : LocalTarget m id key.id := by
      generalize eq : key.id = owner at slot ⊢
      cases slot with
      | localSlot hp hb _ _ _ _ _ own => exact .named hx hb own hp
    simp [classTarget?, localTarget_iff.mp target, classSlot_iff.mp slot]
  · intro found
    unfold classTarget? at found
    cases sel : m.localOwner? id with
    | none => simp [sel] at found
    | some owner =>
      simp only [sel] at found
      have slot := classSlot_iff.mpr found
      have orig := slot
      cases localTarget_iff.mpr sel with
      | named hx _ _ hp =>
        cases slot with
        | localSlot h =>
          rw [h] at hp
          cases hp
          exact .bound hx orig

theorem classTarget_alias {m : Memory} {id alias : String}
    (same : m.lookup id = m.lookup alias) (p : Program) (name : String) :
    m.classTarget? p id name = m.classTarget? p alias name := by
  simp only [classTarget?, localOwner_alias same]

end Theseus.Memory
