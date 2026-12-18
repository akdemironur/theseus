import Theseus.ClassIndependence
import Theseus.LocalEdit

namespace Theseus.Memory

/-- The declaration, class layout and destructor registration survive
    any edit outside the complete object and its ordinary fields.
    Checking a reference slot does not inspect its referent. -/
theorem ClassSlot.congr {m n : Memory} {key : ClassKey} {id name : String}
    (slot : ClassSlot p m id name key) (root : m.blocks[key.addr.block]? = some (some b))
    (same : SameBlocks (fun j => j = key.addr.block ∨ ownsField b j = true) m n) :
    ClassSlot p n id name key := by
  cases slot with
  | @localSlot a old r hx hb hr rt nz ix kind own ty len elems pos arr pref flat due =>
    have eq := hb.symm.trans root
    cases eq
    refine .localSlot ?_ ((same.keep _ (.inl rfl)).trans hb) hr ?_ nz ix kind own ty
      len elems pos arr pref ?_ ?_
    · simpa only [lookup, same.scopes] using hx
    · simpa only [inConstant, constantFloor, same.scopes] using rt
    · simp only [flatFields, Bool.and_eq_true, List.all_eq_true] at flat ⊢
      refine ⟨flat.1, ?_⟩
      rintro ⟨f, param⟩ mem
      have valid := flat.2 (f, param) mem
      cases ref : f.isRef with
      | true => simpa [ref] using valid
      | false =>
        cases bind : f.binding with
        | none => simp [ref, bind] at valid
        | some x =>
          have owns : ownsField b x.block = true :=
            List.any_eq_true.mpr ⟨f, (List.of_mem_zip mem).1, by simp [ref, bind]⟩
          simpa [ref, bind, same.keep x.block (.inr owns)] using valid
    · simpa only [scheduled, same.scopes] using due

/-- The root and the same individual fields are written on replay.
    Every other block retains the value it had in the replay store. -/
private theorem editClass_frame {m n : Memory} {key : ClassKey}
    (root : m.blocks[key.addr.block]? = some (some b))
    (same : SameBlocks (fun j => j = key.addr.block ∨ ownsField b j = true) m n)
    (op : ClassAction) :
    SameBlocks (fun j => j = key.addr.block ∨ ownsField b j = true)
      (m.editClass key b op) (n.editClass key b op) ∧
    SameBlocks (fun j => ¬(j = key.addr.block ∨ ownsField b j = true)) n (n.editClass key b op) := by
  have left : ClassImage m (m.editClass key b op) key b op := (classImage_iff root).mpr rfl
  have right : ClassImage n (n.editClass key b op) key b op :=
    (classImage_iff ((same.keep _ (.inl rfl)).trans root)).mpr rfl
  refine ⟨⟨same.scopes, ?_⟩, ⟨right.scopes, ?_⟩⟩
  · intro j part
    by_cases eq : j = key.addr.block
    · subst j; exact right.root.trans left.root.symm
    have owns := part.resolve_left eq
    rw [right.members j eq owns, left.members j eq owns, same.keep j part]
  · intro j outside
    exact right.other j (fun eq => outside (.inl eq))
      (Bool.eq_false_iff.mpr fun owns => outside (.inr owns))

private def checkedChange (p : Program) (key : ClassKey) (op : ClassAction) (m : Memory) :
    Except Fault Memory :=
  if m.classSlot? p key.id key.name = some key then m.changeClass key op
  else .error (.unsupported "invalid class destination")

private theorem runClassPath_cons (p : Program) (key : ClassKey) (m : Memory)
    (op : ClassAction) (ops : List ClassAction) :
    runClassPath p key m (op :: ops) =
      (checkedChange p key op m >>= fun mid => runClassPath p key mid ops) := by
  by_cases target : m.classSlot? p key.id key.name = some key <;>
    simp [runClassPath, checkedChange, target, Bind.bind, Except.bind, throw]
  rfl

private theorem checkedChange_local {m : Memory} {key : ClassKey}
    (slot : ClassSlot p m key.id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b)) (op : ClassAction) :
    LocalEdit (fun j => j = key.addr.block ∨ ownsField b j = true) m (checkedChange p key op) := by
  have replay {n : Memory}
      (same : SameBlocks (fun j => j = key.addr.block ∨ ownsField b j = true) m n) :
      checkedChange p key op n = if classAllowed b.phase op then .ok (n.editClass key b op)
        else .error (.unsupported "invalid class lifetime transition") := by
    simp [checkedChange, classSlot_iff.mp (slot.congr root same), changeClass,
      (same.keep _ (.inl rfl)).trans root]
  constructor
  · intro n out same success
    rw [replay (.refl _ _)] at success
    rw [replay same]
    split at success <;> try contradiction
    rename_i valid
    cases success
    exact ⟨_, ite_eq_left valid, editClass_frame root same op⟩
  · intro n f same failure
    rw [replay (.refl _ _)] at failure
    rw [replay same]
    split at failure <;> try contradiction
    rename_i invalid
    rw [ite_eq_right invalid]
    exact failure

/-- A checked path of arbitrary length depends only on its initial
    ordinary storage and scopes. Reservation can clear reference bindings
    without changing which blocks the next operation owns. -/
theorem classPath_local {m : Memory} {key : ClassKey}
    (slot : ClassSlot p m key.id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b)) (ops : List ClassAction) :
    LocalEdit (fun j => j = key.addr.block ∨ ownsField b j = true) m
      (fun n => runClassPath p key n ops) := by
  induction ops generalizing m b with
  | nil => exact .pure _ _
  | cons op ops ih =>
    simp only [runClassPath_cons]
    apply LocalEdit.bind (checkedChange_local slot root op)
    intro mid start
    have step : ClassTransition m key op (.ok mid) :=
      classTransition_iff.mpr (by simpa [checkedChange, classSlot_iff.mp slot] using start)
    simpa only [ownsField_classRoot] using ih (step.slot slot) (step.image root).root

end Theseus.Memory
