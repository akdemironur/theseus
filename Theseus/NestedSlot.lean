import Theseus.ClassShape
import Theseus.ClassTarget
import Theseus.TreeTransition

namespace Theseus.Memory

/-- A complete automatic declaration together with its entire owned
    member tree. A reference binding is not an ownership edge. -/
inductive NestedSlot (p : Program) (m : Memory) (id name : String) : ClassKey → List Nat → Prop where
  | owned : ClassOwner p m id name key b r → NestedFields m p key.addr b r ids →
      NestedSlot p m id name key ids

def nestedSlot? (m : Memory) (p : Program) (id name : String) : Option (ClassKey × List Nat) := do
  let (key,b,r) ← m.classOwner? p id name
  let ids ← m.nestedFields p key.addr b r
  return (key,ids)

theorem nestedSlot_iff {id name : String} :
    NestedSlot p m id name key ids ↔ m.nestedSlot? p id name = some (key,ids) := by
  constructor
  · rintro ⟨owner, fields⟩
    simp [nestedSlot?, classOwner_iff.mp owner, nestedFields_iff.mp fields]
  · intro h
    rcases he : m.classOwner? p id name with _ | ⟨key',b,r⟩ <;> simp [nestedSlot?, he] at h
    cases fields : m.nestedFields p key'.addr b r <;> simp [fields] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .owned (classOwner_iff.mpr he) (nestedFields_iff.mpr fields)

inductive NestedTarget (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | bound : LocalTarget m id owner → NestedSlot p m owner name key ids →
      NestedTarget p m id name key

def nestedTarget? (m : Memory) (p : Program) (id name : String) : Option ClassKey := do
  let owner ← m.localOwner? id
  return (← m.nestedSlot? p owner name).1

theorem nestedTarget_iff {id name : String} :
    NestedTarget p m id name key ↔ m.nestedTarget? p id name = some key := by
  constructor
  · rintro ⟨bound, slot⟩
    simp [nestedTarget?, localTarget_iff.mp bound, nestedSlot_iff.mp slot]
  · intro h
    cases own : m.localOwner? id with
    | none => simp [nestedTarget?, own] at h
    | some owner =>
      rcases hs : m.nestedSlot? p owner name with _ | ⟨k,ids⟩ <;> simp [nestedTarget?, own, hs] at h
      subst k
      exact .bound (localTarget_iff.mpr own) (nestedSlot_iff.mpr hs)

def treeAt? (m : Memory) (p : Program) (key : ClassKey) : Option (List Nat) := do
  let (k,ids) ← m.nestedSlot? p key.id key.name
  if k = key then some ids else none

theorem treeAt_iff :
    NestedSlot p m key.id key.name key ids ↔ m.treeAt? p key = some ids := by
  rw [nestedSlot_iff]
  rcases hs : m.nestedSlot? p key.id key.name with _ | ⟨k,xs⟩ <;> simp [treeAt?, hs]


theorem NestedSlot.not_flat {id : String} (slot : NestedSlot p m id name key ids) :
    ∀ k, ¬ClassSlot p m id name k := by
  rintro k flat
  cases slot with
  | owned owner fields =>
    have h := classSlot_iff.mp flat
    simp [classSlot?, classOwner_iff.mp owner, fields.not_flat] at h

theorem NestedTarget.not_flat {id : String} (target : NestedTarget p m id name key) :
    ∀ k, ¬ClassTarget p m id name k := by
  rintro k flat
  cases target with
  | bound own slot =>
    have h := classTarget_iff.mp flat
    simp only [classTarget?, localTarget_iff.mp own] at h
    exact slot.not_flat k (classSlot_iff.mpr h)

end Theseus.Memory
