import Theseus.ClassPlacement
import Theseus.TreeInvariants
import Theseus.Semantics

namespace Theseus
open Memory

/-- Arbitrary member depth, with the declaration selected directly or
    through a checked reference. No old destructor survives reservation,
    even if argument evaluation exits before the constructor starts. -/
theorem nested_reserve {m : Memory} {key : ClassKey} {id : String}
    (alias : LocalTarget m id key.id)
    (owner : ClassOwner p m key.id key.name key b r)
    (shape : NestedFields m p key.addr b r ids)
    (root : m.blocks[key.addr.block]? = some (some b))
    (ready : AllowedClassAction b.phase .reserve)
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    ∃ mid, Step p mode (.live (.eval (.placeClass i id key.name e) :: k) vs m)
        (.live (.eval e :: .commitClass i key :: k) vs mid) ∧
      NestedSlot p mid key.id key.name key ids ∧ mid.scopes = m.scopes ∧
      mid.memberActions (.loc key.addr) = [] ∧
      mid.blocks[key.addr.block]? = some (some (classRoot key b .reserve)) := by
  have slot : NestedSlot p m key.id key.name key ids := .owned owner shape
  have single : b.elements = none := by
    generalize key.id = x, key.name = name at owner
    cases owner; assumption
  have change : TreeTransition m key ids .reserve (.ok (m.editTree key ids b .reserve)) :=
    .change root ready (by simp [TreeReady]) ((treeImage_iff root).mpr rfl)
  exact ⟨_, .placeClass (.nested (.bound alias slot) (.tree (slot.not_flat key) (.changed slot change))),
    .owned (change.owner owner) (change.shape root shape), (change.image root).scopes,
    change.no_actions root single shape (.inl rfl), (change.image root).root⟩

/-- [basic.life]/1. Only completion of the entire tree publishes its
    owner. No field location or value changes at publication. -/
theorem nested_publish {m : Memory} {key : ClassKey}
    (slot : NestedSlot p m key.id key.name key ids)
    (root : m.blocks[key.addr.block]? = some (some b)) (building : b.phase = .constructing)
    (ready : TreeReady m ids .publish)
    (mode : Policy) (i : Info) (k : Code) (vs : Stack) :
    ∃ out, Step p mode (.live (.commitClass i key :: k) vs m)
        (.live k (.ptr key.addr :: vs) out) ∧ out.scopes = m.scopes ∧
      out.blocks[key.addr.block]? = some (some {b with phase := .live}) ∧
      ∀ j, j ≠ key.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have change : TreeTransition m key ids .publish (.ok (m.editTree key ids b .publish)) :=
    .change root (building.symm ▸ AllowedClassAction.complete) ready ((treeImage_iff root).mpr rfl)
  have image := change.image root
  refine ⟨_, .commitClass (.tree (slot.not_flat key) (.changed slot change)), image.scopes,
    image.root, ?_⟩
  intro j ne
  by_cases mem : j ∈ ids
  · rw [image.child j ne mem]
    rcases m.blocks[j]? with _ | (_ | _) <;> rfl
  · exact image.other j ne mem

/-- [except.ctor]/3. In either unwind path, pending members precede the
    guard that retains storage and resumes the same exception. This
    statement does not assume termination of the scheduled destructors. -/
theorem nested_unwind {m : Memory} {key : ClassKey} {i : Info}
    (slot : NestedSlot p m key.id key.name key ids)
    (root : m.blocks[key.addr.block]? = some (some b))
    (phase : AllowedClassAction b.phase (.retire i.atLoc))
    (mode : Policy) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    ∃ code, MemberCleanup m b.fields (.finishClass i key :: .propagate ex :: k) code ∧
      ∀ guard, guard = Instr.commitClass i key ∨ guard = Instr.retireClass i key →
      Steps p mode 2 (.live (.propagate ex :: guard :: k) vs m) (.live code vs m) := by
  have plan := (retainedCleanup_iff (i := i) (k := .propagate ex :: k) slot root).mpr rfl
  refine ⟨_, plan, ?_⟩
  rintro _ (rfl | rfl) <;>
    exact .cons (.unwindCleanup (code := [.retireClass i key]) (rest := k) rfl)
      (.cons (.retireClass (.nested slot root phase plan)) .refl)

/-- If a member throws, the remaining tail runs before this guard. Never
    re-scan consumed actions. The handler sees the ended tree, at the same
    addresses and with exactly the original lexical obligations. -/
theorem nested_finish_unwind {m : Memory} {key : ClassKey} {i : Info}
    (owner : ClassOwner p m key.id key.name key b r)
    (shape : NestedFields m p key.addr b r ids)
    (root : m.blocks[key.addr.block]? = some (some b))
    (phase : AllowedClassAction b.phase (.retire i.atLoc))
    (mode : Policy) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    ∃ dead, Steps p mode 2 (.live (.propagate ex :: .finishClass i key :: k) vs m)
        (.live (.propagate ex :: k) vs dead) ∧
      NestedSlot p dead key.id key.name key ids ∧ dead.scopes = m.scopes ∧
      dead.blocks[key.addr.block]? = some (some (classRoot key b (.retire i.atLoc))) ∧
      ∃ again, TreeTransition dead key ids .reserve (.ok again) := by
  have slot : NestedSlot p m key.id key.name key ids := .owned owner shape
  have change : TreeTransition m key ids (.retire i.atLoc)
      (.ok (m.editTree key ids b (.retire i.atLoc))) :=
    .change root phase (by simp [TreeReady]) ((treeImage_iff root).mpr rfl)
  obtain ⟨again, _, retry, _⟩ := change.retry owner shape
  exact ⟨_, .cons (.unwindCleanup (code := [.finishClass i key]) (rest := k) rfl)
      (.cons (.finishClass (.tree (slot.not_flat key) (.changed slot change))) .refl),
    .owned (change.owner owner) (change.shape root shape), (change.image root).scopes,
    (change.image root).root, again, retry⟩

end Theseus
