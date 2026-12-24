import Theseus.ClassTarget
import Theseus.ClassIdentity
import Theseus.Semantics

namespace Theseus

open Memory

/-- [expr.new]/23. Every constructor schedule starts in a reserved
    generation. The commit sits behind the entire initializer. -/
theorem class_reserve {m : Memory} {key : ClassKey}
    (slot : ClassSlot p m key.id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b))
    (ready : AllowedClassAction b.phase .reserve)
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    ∃ mid, Step p mode (.live (.eval (.placeClass i key.id key.name e) :: k) vs m)
        (.live (.eval e :: .commitClass i key :: k) vs mid) ∧
      ClassSlot p mid key.id key.name key ∧ mid.scopes = m.scopes ∧
      mid.blocks[key.addr.block]? = some (some (classRoot key b .reserve)) := by
  have change : ClassTransition m key .reserve (.ok (m.editClass key b .reserve)) :=
    .change root ready ((classImage_iff root).mpr rfl)
  exact ⟨_, .placeClass (.found slot.target (.changed slot change)), change.slot slot,
    (change.image root).scopes, (change.image root).root⟩

/-- The successful continuation returns the stable address, preserving
    every other block and the original lexical order of destruction. -/
theorem class_publish {m : Memory} {key : ClassKey}
    (slot : ClassSlot p m key.id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b)) (building : b.phase = .constructing)
    (mode : Policy) (i : Info) (k : Code) (vs : Stack) :
    ∃ out, Step p mode (.live (.commitClass i key :: k) vs m)
        (.live k (.ptr key.addr :: vs) out) ∧ out.scopes = m.scopes ∧
      out.blocks[key.addr.block]? = some (some {b with phase := .live}) ∧
      ∀ j, j ≠ key.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have change : ClassTransition m key .publish (.ok (m.editClass key b .publish)) :=
    .change root (building.symm ▸ AllowedClassAction.complete) ((classImage_iff root).mpr rfl)
  exact ⟨_, .commitClass (.changed slot change), (change.image root).scopes,
    (change.publish root).2⟩

/-- [except.ctor]/2–3. Throwing arguments and failed constructors meet
    the commit guard. A throwing explicit destructor meets the retirement
    guard. Both resume with exactly the original exception and stack.
    The handler can retry at the same address without re-registering. -/
theorem class_unwind {m : Memory} {key : ClassKey} {i : Info}
    (slot : ClassSlot p m key.id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b))
    (phase : AllowedClassAction b.phase (.retire i.atLoc))
    (mode : Policy) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    ∃ dead, (∀ guard, guard = Instr.commitClass i key ∨ guard = Instr.retireClass i key →
      Steps p mode 2 (.live (.propagate ex :: guard :: k) vs m)
        (.live (.propagate ex :: k) vs dead)) ∧
      ClassSlot p dead key.id key.name key ∧ dead.scopes = m.scopes ∧
      dead.blocks[key.addr.block]? = some (some (classRoot key b (.retire i.atLoc))) ∧
      ∃ again, ClassTransition dead key .reserve (.ok again) := by
  have change : ClassTransition m key (.retire i.atLoc) (.ok (m.editClass key b (.retire i.atLoc))) :=
    .change root phase ((classImage_iff root).mpr rfl)
  obtain ⟨_, again, _, _, _, _, _, retry, _⟩ := change.retry slot root
  refine ⟨_, ?_, change.slot slot, (change.image root).scopes, (change.image root).root,
    again, retry⟩
  rintro _ (rfl | rfl) <;>
    exact .cons (.unwindCleanup (code := [.retireClass i key]) (rest := k) rfl)
      (.cons (.retireClass (.flat slot (.changed slot change))) .refl)

/-- [basic.life]/9. If the original registration is still pending at
    scope exit and no replacement has discharged the obligation, cleanup
    includes that call. Reaching the call diagnoses the point of retirement. -/
theorem class_owed_exit {m : Memory} {key : ClassKey} {s : Scope}
    (scopes : m.scopes = s :: ss) (pending : (key.dtor, Value.loc key.addr) ∈ s.exits)
    (root : m.blocks[key.addr.block]? = some (some b)) (owed : b.owedAt = some loc)
    (p : Program) (mode : Policy) (k : Code) (vs : Stack) :
    Instr.destroy key.dtor (.loc key.addr) ∈ cleanupCode m ∧
    Step p mode (.live (.destroy key.dtor (.loc key.addr) :: k) vs m)
      (.final (.fault (.ub s!"{loc}: destruction outside its lifetime"))) := by
  constructor
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨_, owed_actions scopes pending root owed, rfl⟩)
  · exact .destroy (.missing (by simp [missingReplacement, root, owed]))

private theorem same_location {obj : Value} {a : Addr} (h : (obj == .loc a) = true) :
    obj = .loc a := by
  cases obj <;> try contradiction
  rename_i b
  change (b == a) = true at h
  cases a; cases b
  change (_ == _ && _ == _) = true at h
  simp at h
  cases h.left; cases h.right; rfl

/-- A checked target identifies an actual lexical registration. Equality
    of the location includes the element index and the value category. -/
theorem Memory.ClassSlot.pending {m : Memory} {key : ClassKey} {id name : String}
    (slot : ClassSlot p m id name key) :
    ∃ inner s outer, m.scopes = inner ++ s :: outer ∧
      key.addr.block ∈ s.owned ∧ (key.dtor, Value.loc key.addr) ∈ s.exits := by
  cases slot with
  | localSlot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ due =>
    obtain ⟨s, member, test⟩ := List.any_eq_true.mp due
    obtain ⟨owned, exit⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨⟨d, v⟩, pending, eq⟩ := List.any_eq_true.mp exit
    obtain ⟨fn, obj⟩ := Bool.and_eq_true_iff.mp eq
    obtain ⟨inner, outer, scopes⟩ := List.mem_iff_append.mp member
    refine ⟨inner, s, outer, scopes, List.contains_iff_mem.mp owned, ?_⟩
    rw [eq_of_beq fn, same_location obj] at pending
    exact pending

/-- Connect retirement to the original implicit call. Other scopes may
    unwind first. Only the registration, the retained block and the
    remaining scope suffix are needed at the point of cleanup. -/
theorem class_retirement_due {m dead : Memory} {key : ClassKey} {id name : String}
    (slot : ClassSlot p m id name key) (nontrivial : key.dtor.isEmpty = false)
    (change : ClassTransition m key (.retire loc) (.ok dead)) :
    ∃ inner s outer, dead.scopes = inner ++ s :: outer ∧
      ∀ later : Memory, later.scopes = s :: outer →
        later.blocks[key.addr.block]? = dead.blocks[key.addr.block]? →
        Instr.destroy key.dtor (.loc key.addr) ∈ cleanupCode later ∧
        ∀ mode k vs, Step p mode (.live (.destroy key.dtor (.loc key.addr) :: k) vs later)
          (.final (.fault (.ub s!"{loc}: destruction outside its lifetime"))) := by
  obtain ⟨inner, s, outer, scopes, _, pending⟩ := (change.slot slot).pending
  refine ⟨inner, s, outer, scopes, ?_⟩
  intro later suffix same
  cases change with
  | change _ _ image =>
    have due := class_owed_exit (key := key) (loc := loc) suffix pending (same.trans image.root)
      (by simp [classRoot, nontrivial]) p
    exact ⟨(due .fixed [] []).1, fun mode k vs => (due mode k vs).2⟩

end Theseus
