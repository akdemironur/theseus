import Theseus.ClassStorage

namespace Theseus.Memory

/-- [basic.life]/8. Reserving a complete replacement changes the
    identities of all corresponding ordinary subobjects. No old child
    destructor remains pending. Reference bindings do not own storage. -/
def treeField (op : ClassAction) (parent : Block) (j : Nat) (c : Block) : Block :=
  match op with
  | .reserve => {classField .reserve c with
      destructor := none
      fields := c.fields.map fun f => if f.isRef then {f with binding := none} else f}
  | .retire loc => {classField (.retire loc) c with destructor := none}
  | .start z => if ownsField parent j then classField (.start z) c else c
  | .publish => c

/-- Pointwise specification over the old store. In particular a kept
    pointer to an ordinary grandchild keeps exactly the same coordinate. -/
structure TreeImage (m out : Memory) (key : ClassKey) (ids : List Nat) (b : Block)
    (op : ClassAction) : Prop where
  scopes : out.scopes = m.scopes
  root : out.blocks[key.addr.block]? = some (some (classRoot key b op))
  child : ∀ j, j ≠ key.addr.block → j ∈ ids →
    out.blocks[j]? = m.blocks[j]?.map (Option.map (treeField op b j))
  other : ∀ j, j ≠ key.addr.block → j ∉ ids → out.blocks[j]? = m.blocks[j]?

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

/-- A completed child has transferred its destructor to its parent.
    Even the trivial case has a marker (the empty string). Publication
    requires every owned slot to have completed, at every depth. -/
def readyMember (c : Block) : Bool :=
  c.phase == .live && match c.ty with
  | some (.record _) => c.destructor.isSome
  | _ => true

def TreeReady (m : Memory) (ids : List Nat) (op : ClassAction) : Prop :=
  op = .publish → ∀ j ∈ ids, ∃ c, m.blocks[j]? = some (some c) ∧ readyMember c = true

def treeReady (m : Memory) (ids : List Nat) (op : ClassAction) : Bool :=
  op != .publish || ids.all fun j => m.blocks[j]?.join.any readyMember

theorem treeReady_iff : TreeReady m ids op ↔ m.treeReady ids op = true := by
  cases op <;> simp [TreeReady, treeReady, List.all_eq_true, Option.any_eq_true, Option.join_eq_some_iff]

inductive TreeTransition (m : Memory) (key : ClassKey) (ids : List Nat) (op : ClassAction) :
    Except Fault Memory → Prop where
  | change : m.blocks[key.addr.block]? = some (some b) →
      AllowedClassAction b.phase op → TreeReady m ids op → TreeImage m out key ids b op →
      TreeTransition m key ids op (.ok out)
  | invalid : (∀ b, m.blocks[key.addr.block]? = some (some b) → ¬AllowedClassAction b.phase op) →
      TreeTransition m key ids op (.error (.unsupported "invalid class lifetime transition"))
  | incomplete : m.blocks[key.addr.block]? = some (some b) →
      AllowedClassAction b.phase op → ¬TreeReady m ids op →
      TreeTransition m key ids op (.error (.unsupported "incomplete class member initialization"))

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
