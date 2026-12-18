import Theseus.TreeExchange

namespace Theseus
open Memory

/-- A successful lifetime path for one complete object cannot retarget
    an alias of a second one. No separation of reference values is needed. -/
theorem Memory.TreePath.other_target {m out : Memory} {x y : ClassKey} {id name : String}
    (path : TreePath p x m ops (.ok out))
    (sx : NestedSlot p m x.id x.name x xs) (target : NestedTarget p m id name y)
    (distinct : x.addr.block ≠ y.addr.block) :
    NestedTarget p out id name y := by
  cases target with
  | bound origin sy =>
    obtain ⟨slot, _, same⟩ := path.other_owner sx sy distinct
    have scopes := ((treePath_local sx ops).frame (treePath_iff.mp path)).scopes
    refine .bound ?_ slot
    cases origin with
    | named hx hb own hp =>
      cases sy with
      | owned owner _ =>
        cases owner with
        | localSlot orig =>
          rw [orig] at hp
          cases hp
          exact .named (by simpa [lookup, scopes] using hx)
            ((same _ List.mem_cons_self).trans hb) own (by simpa [lookup, scopes] using orig)

/-- The path harness and the machine instruction perform the same
    checked transition. The live continuation retains the resulting store. -/
theorem Memory.NestedSlot.update_live_iff {m out : Memory} {key : ClassKey}
    (slot : NestedSlot p m key.id key.name key ids) :
    ClassUpdate p i m key op (fun n => .live k vs n) (.live k vs out) ↔
      TreePath p key m [op] (.ok out) := by
  rw [classUpdate_iff, treePath_iff]
  simp only [applyClass, mt classSlot_iff.mpr (slot.not_flat key), ↓reduceIte, applyNested,
    treeAt_iff.mp slot, runTreePath, treeStep]
  cases move : m.changeTree key ids op with
  | error f => cases f <;> simp [checked, invalid, Bind.bind, Except.bind]
  | ok _ => simp [Bind.bind, Except.bind]

theorem Step.commitClass_tree_iff {m out : Memory} {key : ClassKey}
    (slot : NestedSlot p m key.id key.name key ids) :
    Step p mode (.live (.commitClass i key :: k) vs m) (.live k (.ptr key.addr :: vs) out) ↔
      TreePath p key m [.publish] (.ok out) := by
  rw [← slot.update_live_iff (i := i) (k := k) (vs := .ptr key.addr :: vs)]
  constructor
  · intro step; cases step with | commitClass ok => exact ok
  · exact Step.commitClass

theorem Step.placeClass_tree_iff {m out : Memory} {key : ClassKey} {id : String}
    (alias : LocalTarget m id key.id)
    (slot : NestedSlot p m key.id key.name key ids) :
    Step p mode (.live (.eval (.placeClass i id key.name e) :: k) vs m)
        (.live (.eval e :: .commitClass i key :: k) vs out) ↔
      TreePath p key m [.reserve] (.ok out) := by
  have target : NestedTarget p m id key.name key := .bound alias slot
  have none : m.classTarget? p id key.name = Option.none := by
    cases h : m.classTarget? p id key.name with
    | none => rfl
    | some k => exact (target.not_flat k (classTarget_iff.mpr h)).elim
  constructor
  · intro step
    cases step with
    | placeClass ok =>
      have entry := classPlacement_iff.mp ok
      simp only [classPlacement, selectClass, none, nestedTarget_iff.mp target] at entry
      exact (slot.update_live_iff (i := i) (k := .eval e :: .commitClass i key :: k) (vs := vs)).mp
        (classUpdate_iff.mpr entry)
  · intro path
    exact .placeClass (.nested target (slot.update_live_iff.mpr path))

end Theseus
