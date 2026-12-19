import Theseus.Library.IntList.Addition
import Theseus.Library.IntList.Contract

/-! Installing a single fresh node preserves the old chain. Exactly
three of the eight new slots survive method exit. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs : List Node} {x : Int} {j : Nat}

theorem added.prior (lt : j < m.blocks.size) : (added m xs x).blocks[j]? = m.blocks[j]? := by
  rw [added.expanded]
  simp only [Object.holes,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

@[simp] theorem added.size : (added m xs x).blocks.size = m.blocks.size + 8 := by
  rw [added.expanded]
  simp [Object.holes_size,Nat.add_assoc]

theorem added.node (rt : m.constantFloor = none) :
    NodeAt (added m xs x) (newNode m x) (top xs) := by
  refine ⟨Nat.succ_ne_zero _,?_,
    ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  all_goals
    rw [added.expanded]
    simp only [Object.holes,Node.data,Node.next,newNode,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

theorem added.retired (lo : m.blocks.size ≤ j) (hi : j < (added m xs x).blocks.size)
    (other : ¬(newNode m x).owns j) : (added m xs x).blocks[j]? = some none := by
  rw [added.size] at hi
  simp only [Node.owns,newNode] at other
  rw [added.expanded]
  simp only [Object.holes,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem Ready.extended (h : Ready m s xs) : Ready (added m xs x) s xs :=
  h.transport (fun _ mem => added.prior (h.layout.owned mem)) h.runtime

theorem Ready.pushed (h : Ready m s xs) :
    Ready (IntList.pushed m s xs x) s (newNode m x :: xs) := by
  have ext := h.extended (x := x)
  have hold := added.node (xs := xs) (x := x) h.runtime
  have disjoint : ∀ j, (newNode m x).owns j → ¬footprint s xs j := by
    intro j own mem
    have := h.layout.owned mem
    simp only [newNode,Node.owns] at own
    omega
  refine ⟨h.nz,?_,ext.field.after (w := .ptr (newNode m x).loc) trivial,
    .cons (hold.transport ?_ h.runtime) (ext.chain.transport ?_ h.runtime),
    separated_cons.mpr ⟨fun j own old => disjoint j own (.inr old),h.sep⟩,?_⟩
  · have ne : s.field.block ≠ s.root := by simp [Site.field]
    simp [IntList.pushed,prepend,put,ne,ext.header]
  · intro j own
    have ne : s.field.block ≠ j := by rintro rfl; exact disjoint _ own (.inl s.ownsField)
    simp [IntList.pushed,prepend,put,ne]
  · intro j old
    have ne : s.field.block ≠ j := by rintro rfl; exact h.distinct _ s.ownsField old
    simp [IntList.pushed,prepend,put,ne]
  · intro j site mem
    exact (inside_cons.mp mem).elim (fun own => disjoint _ own (.inl site)) (h.distinct _ site)

theorem Ready.push_effect (h : Ready m s xs) : Effect m (IntList.pushed m s xs x) s xs (.push x) := by
  have changed : Changes (added m xs x) (IntList.pushed m s xs x) 0 (footprint s xs) :=
    Changes.write h.extended.field _ (.inl s.ownsField)
  refine ⟨rfl,by rw [changed.size,added.size]; rfl,?_,fun _ e => False.elim e,?_,?_,?_⟩
  · intro j lt away _
    exact (changed.same j (by rw [added.size]; omega) away).trans (added.prior lt)
  · intro j lo hi away
    apply changed.dead
    rw [changed.size] at hi
    exact added.retired lo hi (fun own => away (inside_cons.mpr (.inl own)))
  · intro j b live _
    exact changed.shape j b ((added.prior (Array.getElem?_eq_some_iff.mp live).choose).trans live)
  · intro j dead
    exact changed.dead j ((added.prior (Array.getElem?_eq_some_iff.mp dead).choose).trans dead)

end Theseus.Library.IntList
