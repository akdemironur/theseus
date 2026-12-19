import Theseus.Logic.Segment
import Theseus.AllocationTrace

/-! A segment with no rollback or dynamic storage events at *any*
step, under all the choices of the machine. It forgets to the ordinary
segment for use with the indexed WP. Automatic storage can change. -/
namespace Theseus.Logic
open CoreLife (outgoing mem_outgoing)

def SameInventory (m out : Memory) : Prop :=
  ∀ j, AllocationTrace.token m j = AllocationTrace.token out j

namespace SameInventory
variable {m mid out : Memory} {k rest : Code} {vs ws : Stack} {b : Block}

open AllocationTrace

theorem refl : SameInventory m m := fun _ => rfl

theorem symm (h : SameInventory m out) : SameInventory out m := fun j => (h j).symm

theorem trans (h : SameInventory m mid) (g : SameInventory mid out) :
    SameInventory m out := fun j => (h j).trans (g j)

theorem scopes (h : m.blocks = out.blocks) : SameInventory m out := by
  intro j
  simp only [token,h]

theorem auto (h : out.blocks = m.blocks.push (some b)) (kind : b.storage = .auto) :
    SameInventory m out := by
  intro j
  by_cases eq : j = m.blocks.size
  · simp [token,h,eq,kind]
  simp [token,h,Array.getElem?_push,eq]

theorem hole (h : out.blocks = m.blocks.push none) :
    SameInventory m out := by
  intro j
  by_cases eq : j = m.blocks.size
  · simp [token,h,eq]
  simp [token,h,Array.getElem?_push,eq]

private theorem membership (m : Memory) (a : Token) :
    a ∈ inventory m ↔ ∃ i, token m i = some a := by
  rw [inventory,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,e⟩; exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    refine ⟨i,List.mem_range.mpr ?_,e⟩
    apply Nat.lt_of_not_ge
    intro h
    simp [token,Array.getElem?_eq_none h] at e

theorem silent (h : SameInventory m out) :
    observe (.live k vs m) (.live rest ws out) = [] := by
  have eq : token m = token out := funext h
  simp [observe,difference,List.eq_nil_iff_forall_not_mem,membership,eq]
  intro a
  constructor <;> intro x i present absent <;> exact (absent i present).elim

end SameInventory

inductive Stable (p : Program) : State → State → Prop where
  | refl : Stable p s s
  | next :
      (∀ u, Step p .all (.live k vs m) u → RollbackTrace.observe (.live k vs m) u = []) →
      (∀ u, Step p .all (.live k vs m) u → AllocationTrace.observe (.live k vs m) u = []) →
      (∀ u, Step p .all (.live k vs m) u → Stable p u t) →
      Stable p (.live k vs m) t

namespace Stable
variable {p : Program} {s t u : State} {m out : Memory} {k rest : Code} {vs ws : Stack}

theorem to (h : Stable p s t) : To p s t := by
  induction h with
  | refl => exact .refl
  | next no _ _ ih => exact .next (w := []) (v := []) no ih

theorem trans (h : Stable p s t) (g : Stable p t u) : Stable p s u := by
  induction h with
  | refl => exact g
  | next no same _ ih => exact .next no same (fun y hy => ih y hy g)

theorem one (h : outgoing p (.live k vs m) = [.live rest ws out])
    (obs : RollbackTrace.observe (.live k vs m) (.live rest ws out) = [])
    (same : SameInventory m out) :
    Stable p (.live k vs m) (.live rest ws out) := by
  have hy : ∀ y, Step p .all (.live k vs m) y → y = .live rest ws out := by
    intro y hy
    simpa [h] using mem_outgoing.mpr hy
  exact .next (fun y step => by rw [hy y step]; exact obs)
    (fun y step => by rw [hy y step]; exact same.silent)
    (fun y step => by rw [hy y step]; exact .refl)

theorem step (h : outgoing p (.live k vs m) = [.live rest ws m])
    (obs : RollbackTrace.observe (.live k vs m) (.live rest ws m) = [])
    (tail : Stable p (.live rest ws m) t) : Stable p (.live k vs m) t :=
  (one h obs .refl).trans tail

theorem fork {alt : Code}
    (h : outgoing p (.live k vs m) = [.live rest vs m,.live alt vs m])
    (left : RollbackTrace.observe (.live k vs m) (.live rest vs m) = [])
    (right : RollbackTrace.observe (.live k vs m) (.live alt vs m) = [])
    (a : Stable p (.live rest vs m) t) (b : Stable p (.live alt vs m) t) :
    Stable p (.live k vs m) t := by
  have hy : ∀ y, Step p .all (.live k vs m) y → y = .live rest vs m ∨ y = .live alt vs m := by
    intro y hy
    simpa [h] using mem_outgoing.mpr hy
  apply next
  · intro y step
    rcases hy y step with rfl | rfl <;> assumption
  · intro y step
    rcases hy y step with rfl | rfl <;> exact SameInventory.refl.silent
  · intro y step
    rcases hy y step with rfl | rfl <;> assumption

/-- Paths end no later than the first return to the given continuation. -/
inductive Before (p : Program) (stop : State) : State → State → Prop where
  | refl {s : State} : Before p stop s s
  | cons {s u t : State} : s ≠ stop → Step p .all s u → Before p stop u t → Before p stop s t

theorem silent {v : State} (h : Stable p s t) (path : Before p t s u) (before : u ≠ t)
    (go : Step p .all u v) : AllocationTrace.observe u v = [] := by
  induction path with
  | refl => cases h with
    | refl => contradiction
    | next _ no _ => exact no _ go
  | cons ne next _ ih => cases h with
    | refl => contradiction
    | next _ _ more => exact ih (more _ next) before go

end Stable
end Theseus.Logic
