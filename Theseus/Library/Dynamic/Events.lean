import Theseus.AllocationTrace
import Theseus.Machine

/-! Dynamic storage events are a projection of machine steps, independent
of the return value. The last observation describes the actual live store.
This does not attribute ownership transfers to a particular source object. -/

namespace Theseus.AllocationTrace
variable {m out : Memory} {a : Token} {i : Nat} {o : Outcome}
  {k rest : Code} {vs ws : Stack}

theorem token_iff : token m i = some a ↔ i = a.block ∧
    ∃ b, m.blocks[i]? = some (some b) ∧ b.storage = .dynamic a.array ∧ b.size = a.extent := by
  cases a with
  | mk id arr n =>
    cases h : m.blocks[i]? with
    | none => simp [token,h]
    | some v =>
      cases v with
      | none => simp [token,h]
      | some b =>
        cases kind : b.storage <;> simp [token,h,kind]

def Present (m : Memory) (a : Token) : Prop :=
  ∃ b, m.blocks[a.block]? = some (some b) ∧ b.storage = .dynamic a.array ∧ b.size = a.extent

theorem mem_iff : a ∈ inventory m ↔ Present m a := by
  rw [inventory,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,ha⟩
    obtain ⟨rfl,h⟩ := token_iff.mp ha
    exact h
  · intro h
    obtain ⟨b,hb,info⟩ := h
    exact ⟨_,List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).choose, token_iff.mpr ⟨rfl,b,hb,info⟩⟩

theorem acquire_iff :
    Event.acquire a ∈ observe (.live k vs m) (.live rest ws out) ↔
      Present out a ∧ ¬ Present m a := by
  simp [observe,difference,List.mem_map,List.mem_filter,mem_iff]

theorem release_iff :
    Event.release a ∈ observe (.live k vs m) (.live rest ws out) ↔
      Present m a ∧ ¬ Present out a := by
  simp [observe,difference,List.mem_map,List.mem_filter,mem_iff]

theorem erasure : Event.release a ∉ observe (.live k vs m) (.final o) := by
  simp [observe]

theorem boundary_empty :
    observe (.live k vs m) (.final o) = [.boundary []] ↔ ∀ a, ¬Present m a := by
  simp [observe,← mem_iff,List.eq_nil_iff_forall_not_mem]

/-- Each event word is attached to the transition that produced it.
An observed step from the fixed interpreter is also a legal unrestricted step. -/
inductive Projection (p : Program) (mode : Policy) : State → List Event → State → Prop
  | refl : Projection p mode s [] s
  | cons : Step p mode s t → Projection p mode t w u →
      Projection p mode s (observe s t ++ w) u

variable {p : Program} {mode : Policy} {s t u : State} {w : List Event}

theorem Projection.reaches (h : Projection p mode s w t) : Reaches p mode s t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact .cons h ih

theorem Projection.fixed {label : String} (h : step p s = some (label,t)) :
    Projection p mode s (observe s t) t := by
  simpa using Projection.cons (mode := mode) (step_sound h) Projection.refl

theorem projection_iff : Reaches p mode s t ↔ ∃ w, Projection p mode s w t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,.refl⟩
    | cons step _ ih =>
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.cons step tail⟩
  · rintro ⟨_,path⟩
    exact path.reaches

end Theseus.AllocationTrace
