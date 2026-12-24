import Theseus.ClassStorage

namespace Theseus.Memory

def editTree (m : Memory) (key : ClassKey) (ids : List Nat) (b : Block) (op : ClassAction) :
    Memory :=
  {m with blocks := m.blocks.mapIdx fun j entry =>
    if j = key.addr.block then some (classRoot key b op)
    else if ids.contains j then entry.map (treeField op b j) else entry}

theorem treeImage_iff {m out : Memory} {key : ClassKey}
    (root : m.blocks[key.addr.block]? = some (some b)) :
    TreeImage m out key ids b op ↔ m.editTree key ids b op = out := by
  constructor
  · intro h
    have blocks : (m.editTree key ids b op).blocks = out.blocks := by
      apply Array.ext_getElem?
      intro j
      by_cases eq : j = key.addr.block
      · subst j; simp [editTree, root, h.root]
      by_cases member : j ∈ ids
      · simp [editTree, eq, member, h.child j eq member]
      · simp [editTree, eq, member, h.other j eq member]
    have scopes : (m.editTree key ids b op).scopes = out.scopes := h.scopes.symm
    generalize m.editTree key ids b op = mid at *
    cases mid; cases out; congr
  · rintro rfl
    refine ⟨rfl, by simp [editTree, root], ?_, ?_⟩
    · intro j ne member; simp [editTree, ne, member]
    · intro j ne other; simp [editTree, ne, other]

def treeReady (m : Memory) (ids : List Nat) (op : ClassAction) : Bool :=
  op != .publish || ids.all fun j => m.blocks[j]?.join.any readyMember

theorem treeReady_iff : TreeReady m ids op ↔ m.treeReady ids op = true := by
  cases op <;> simp [TreeReady, treeReady, List.all_eq_true, Option.any_eq_true, Option.join_eq_some_iff]

def changeTree (m : Memory) (key : ClassKey) (ids : List Nat) (op : ClassAction) :
    Except Fault Memory :=
  match m.blocks[key.addr.block]? with
  | some (some b) =>
    if classAllowed b.phase op then
      if m.treeReady ids op then .ok (m.editTree key ids b op)
      else .error (.unsupported "incomplete class member initialization")
    else .error (.unsupported "invalid class lifetime transition")
  | _ => .error (.unsupported "invalid class lifetime transition")

theorem treeTransition_iff :
    TreeTransition m key ids op result ↔ m.changeTree key ids op = result := by
  constructor
  · intro h
    cases h with
    | change hb phase ready image =>
      simp [changeTree, hb, classAllowed_iff.mp phase, treeReady_iff.mp ready, (treeImage_iff hb).mp image]
    | incomplete hb phase no =>
      simp [changeTree, hb, classAllowed_iff.mp phase, mt treeReady_iff.mpr no]
    | invalid bad =>
      rcases hb : m.blocks[key.addr.block]? with _ | (_ | b) <;> simp [changeTree, hb]
      intro impossible; exact (bad b hb (classAllowed_iff.mpr impossible)).elim
  · rintro rfl
    rcases hb : m.blocks[key.addr.block]? with _ | (_ | b) <;> simp only [changeTree, hb]
    · exact .invalid (by simp [hb])
    · exact .invalid (by simp [hb])
    split
    · split
      · exact .change hb (classAllowed_iff.mpr (by assumption)) (treeReady_iff.mpr (by assumption))
          ((treeImage_iff hb).mpr rfl)
      · exact .incomplete hb (classAllowed_iff.mpr (by assumption)) (mt treeReady_iff.mp (by assumption))
    · exact .invalid (by simp [classAllowed_iff, *])

end Theseus.Memory
