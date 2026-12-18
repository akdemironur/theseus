import Theseus.TreePath
import Theseus.TreeSeparation

namespace Theseus.Memory

/-- Publication checks only the owned descendants. In particular a
    reference into a second class does not depend on its lifetime here. -/
theorem TreeReady.congr {m n : Memory}
    (same : ∀ j ∈ ids, n.blocks[j]? = m.blocks[j]?) :
    TreeReady m ids op ↔ TreeReady n ids op := by
  constructor <;> intro ready eq j mem
  · rw [same j mem]; exact ready eq j mem
  · rw [← same j mem]; exact ready eq j mem

theorem treeStep_local {m : Memory} {key : ClassKey}
    (slot : NestedSlot p m key.id key.name key ids) (op : ClassAction) :
    LocalEdit (fun j => j ∈ key.addr.block :: ids) m (treeStep p key op) := by
  constructor
  · intro n out same success
    have other := slot.congr same.scopes same.keep
    simp only [treeStep, treeAt_iff.mp slot] at success
    cases treeTransition_iff.mpr success with
    | @change b _ root allowed ready image =>
      have root' := (same.keep _ List.mem_cons_self).trans root
      let after := n.editTree key ids b op
      have image' : TreeImage n after key ids b op := (treeImage_iff root').mpr rfl
      have ready' : TreeReady n ids op :=
        (TreeReady.congr fun j mem => same.keep j (List.mem_cons_of_mem _ mem)).mp ready
      have replay : TreeTransition n key ids op (.ok after) := .change root' allowed ready' image'
      refine ⟨after, by simp [treeStep, treeAt_iff.mp other, treeTransition_iff.mp replay],
        ⟨image'.scopes.trans (same.scopes.trans image.scopes.symm), ?_⟩, ⟨image'.scopes, ?_⟩⟩
      · intro j inside
        by_cases eq : j = key.addr.block
        · subst j; exact image'.root.trans image.root.symm
        have mem := (List.mem_cons.mp inside).resolve_left eq
        rw [image'.child j eq mem, image.child j eq mem, same.keep j inside]
      · intro j outside
        simp only [List.mem_cons, not_or] at outside
        exact image'.other j outside.1 outside.2
  · intro n f same failure
    have other := slot.congr same.scopes same.keep
    simp only [treeStep, treeAt_iff.mp slot] at failure
    simp only [treeStep, treeAt_iff.mp other]
    have here := same.keep _ List.mem_cons_self
    apply treeTransition_iff.mp
    cases treeTransition_iff.mpr failure with
    | invalid bad => exact .invalid (by rw [here]; exact bad)
    | incomplete root allowed missing =>
      exact .incomplete (here.trans root) allowed
        (mt (TreeReady.congr fun j mem => same.keep j (List.mem_cons_of_mem _ mem)).mpr missing)

theorem treePath_local {m : Memory} {key : ClassKey}
    (slot : NestedSlot p m key.id key.name key ids) (ops : List ClassAction) :
    LocalEdit (fun j => j ∈ key.addr.block :: ids) m (fun n => runTreePath p key n ops) := by
  induction ops generalizing m with
  | nil => exact .pure _ _
  | cons op ops ih =>
    refine (treeStep_local slot op).bind (next := fun n => runTreePath p key n ops) ?_
    intro mid ok
    simp only [treeStep, treeAt_iff.mp slot] at ok
    exact ih ((treeTransition_iff.mpr ok).slot slot)

/-- Changes at one owner preserve the exact destructor order already
    scheduled for another, even when those classes share referents. -/
theorem TreePath.other_owner {m out : Memory} {x y : ClassKey} {id name : String}
    (path : TreePath p x m ops (.ok out))
    (sx : NestedSlot p m x.id x.name x xs) (sy : NestedSlot p m id name y ys)
    (distinct : x.addr.block ≠ y.addr.block) :
    NestedSlot p out id name y ys ∧ out.memberActions (.loc y.addr) = m.memberActions (.loc y.addr) ∧
    ∀ j ∈ y.addr.block :: ys, out.blocks[j]? = m.blocks[j]? := by
  have frame := (treePath_local sx ops).frame (treePath_iff.mp path)
  have same := frame.restrict (t := fun j => j ∈ y.addr.block :: ys) (sy.disjoint sx distinct.symm)
  exact ⟨sy.congr same.scopes same.keep, sy.exits same.keep, same.keep⟩

end Theseus.Memory
