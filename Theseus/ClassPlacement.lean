import Theseus.ObjectReplacement
import Theseus.NestedSlot
import Theseus.MemberCleanup

namespace Theseus

def selectClass (p : Program) (i : Info) (m : Memory) (id name : String)
    (next : ClassKey → State) : State :=
  match m.classTarget? p id name with
  | some key => next key
  | none =>
    match m.nestedTarget? p id name with
    | some key => next key
    | none => checked i (.error (.unsupported "expected a complete automatic class object"))

theorem classSelection_iff {id : String} {next : ClassKey → State → Prop} {run : ClassKey → State}
    (ok : ∀ key t, next key t ↔ run key = t) :
    ClassSelection p i m id name next t ↔ selectClass p i m id name run = t := by
  constructor
  · intro h
    cases h with
    | found slot step => simp [selectClass, Memory.classTarget_iff.mp slot, (ok _ _).mp step]
    | nested slot step =>
      unfold selectClass
      split
      · exact (slot.not_flat _ (Memory.classTarget_iff.mpr (by assumption))).elim
      · simp [Memory.nestedTarget_iff.mp slot, (ok _ _).mp step]
    | missing no absent =>
      unfold selectClass
      split
      · exact (no _ (Memory.classTarget_iff.mpr (by assumption))).elim
      · split
        · exact (absent _ (Memory.nestedTarget_iff.mpr (by assumption))).elim
        · rfl
  · rintro rfl
    unfold selectClass
    split
    · exact .found (Memory.classTarget_iff.mpr (by assumption)) ((ok _ _).mpr rfl)
    · rename_i h
      split
      · exact .nested (Memory.nestedTarget_iff.mpr (by assumption)) ((ok _ _).mpr rfl)
      · rename_i hn
        exact .missing (by intro key target; simpa [h] using Memory.classTarget_iff.mp target)
          (by intro key target; simpa [hn] using Memory.nestedTarget_iff.mp target)

def applyNested (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (op : Memory.ClassAction) (next : Memory → State) : State :=
  match m.treeAt? p key with
  | some ids =>
    match m.changeTree key ids op with
    | .ok out => next out
    | .error f => checked i (.error f)
  | none => checked i (.error (.unsupported "invalid class destination"))

theorem nestedUpdate_iff :
    NestedUpdate p i m key op next t ↔ applyNested p i m key op next = t := by
  constructor
  · intro h
    cases h with
    | changed slot step | failed slot step =>
      simp [applyNested, Memory.treeAt_iff.mp slot, Memory.treeTransition_iff.mp step]
    | stale no =>
      unfold applyNested
      split
      · exact (no _ (Memory.treeAt_iff.mpr (by assumption))).elim
      · rfl
  · rintro rfl
    unfold applyNested
    cases slot : m.treeAt? p key with
    | some ids =>
      dsimp only
      cases h : m.changeTree key ids op with
      | ok _ => exact .changed (Memory.treeAt_iff.mpr slot) (Memory.treeTransition_iff.mpr h)
      | error _ => exact .failed (Memory.treeAt_iff.mpr slot) (Memory.treeTransition_iff.mpr h)
    | none => exact .stale (by intro ids h; simpa [slot] using Memory.treeAt_iff.mp h)

def applyClass (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (op : Memory.ClassAction) (next : Memory → State) : State :=
  if m.classSlot? p key.id key.name = some key then
    match m.changeClass key op with
    | .ok out => next out
    | .error f => checked i (.error f)
  else applyNested p i m key op next

theorem classUpdate_iff :
    ClassUpdate p i m key op next t ↔ applyClass p i m key op next = t := by
  constructor
  · intro h
    cases h with
    | changed slot step | failed slot step =>
      simp [applyClass, Memory.classSlot_iff.mp slot, Memory.classTransition_iff.mp step]
    | tree no step => simp [applyClass, mt Memory.classSlot_iff.mpr no, nestedUpdate_iff.mp step]
  · rintro rfl
    unfold applyClass
    split
    · rename_i slot
      cases h : m.changeClass key op with
      | ok _ => exact .changed (Memory.classSlot_iff.mpr slot) (Memory.classTransition_iff.mpr h)
      | error _ => exact .failed (Memory.classSlot_iff.mpr slot) (Memory.classTransition_iff.mpr h)
    · exact .tree (mt Memory.classSlot_iff.mp (by assumption)) (nestedUpdate_iff.mpr rfl)

/-- [class.dtor]/14, [except.ctor]/2–3. Take one snapshot of the
    completed actions in reverse order. The final guard retains the
    automatic storage even when a child destructor exits by exception. -/
def retainedCleanup (m : Memory) (i : Info) (key : ClassKey) (k : Code) : Code :=
  (m.memberActions (.loc key.addr)).map (fun (d, obj) => .destroy d obj) ++ .finishClass i key :: k

theorem retainedCleanup_iff {m : Memory} {key : ClassKey}
    (slot : Memory.NestedSlot p m key.id key.name key ids)
    (root : m.blocks[key.addr.block]? = some (some b)) :
    MemberCleanup m b.fields (.finishClass i key :: k) code ↔ retainedCleanup m i key k = code := by
  have single : b.elements = none := by
    generalize key.id = id, key.name = name at slot
    cases slot with
    | owned owner _ =>
      cases owner with
      | localSlot _ hb _ _ _ _ _ _ _ _ elems =>
        change m.blocks[_]? = some (some b) at root
        rw [hb] at root; cases root; exact elems
  simp only [memberCleanup_iff, retainedCleanup, Memory.memberActions, root, single]

def retireClass (p : Program) (i : Info) (m : Memory) (key : ClassKey) (k : Code) (vs : Stack) : State :=
  if m.classSlot? p key.id key.name = some key then
    applyClass p i m key (.retire i.atLoc) fun out => .live k vs out
  else match m.treeAt? p key with
    | none => checked i (.error (.unsupported "invalid class destination"))
    | some _ =>
      if m.blocks[key.addr.block]?.join.any (fun b => Memory.classAllowed b.phase (.retire i.atLoc))
      then .live (retainedCleanup m i key k) vs m
      else checked i (.error (.unsupported "invalid class lifetime transition"))

theorem classRetirement_iff :
    ClassRetirement p i m key k vs t ↔ retireClass p i m key k vs = t := by
  constructor
  · intro h
    cases h with
    | flat slot step => simp [retireClass, Memory.classSlot_iff.mp slot, classUpdate_iff.mp step]
    | nested slot hb allowed plan =>
      simp [retireClass, mt Memory.classSlot_iff.mpr (slot.not_flat key), Memory.treeAt_iff.mp slot,
        hb, Memory.classAllowed_iff.mp allowed, (retainedCleanup_iff slot hb).mp plan]
    | invalid slot bad =>
      simp [retireClass, mt Memory.classSlot_iff.mpr (slot.not_flat key), Memory.treeAt_iff.mp slot,
        Option.any_eq_true, Option.join_eq_some_iff, ← Memory.classAllowed_iff]
      intro b h ok; exact (bad b h ok).elim
    | stale no absent =>
      simp only [retireClass, mt Memory.classSlot_iff.mpr no, ↓reduceIte]
      split
      · rfl
      · exact (absent _ (Memory.treeAt_iff.mpr (by assumption))).elim
  · rintro rfl
    unfold retireClass
    split
    · exact .flat (Memory.classSlot_iff.mpr (by assumption)) (classUpdate_iff.mpr rfl)
    · rename_i no
      cases slot : m.treeAt? p key with
      | none =>
        exact .stale (mt Memory.classSlot_iff.mp no) (by intro ids h; simpa [slot] using Memory.treeAt_iff.mp h)
      | some ids =>
        dsimp only
        split
        · rename_i h
          simp only [Option.any_eq_true, Option.join_eq_some_iff, ← Memory.classAllowed_iff] at h
          obtain ⟨b,hb,allowed⟩ := h
          have valid := Memory.treeAt_iff.mpr slot
          exact .nested valid hb allowed ((retainedCleanup_iff valid hb).mpr rfl)
        · rename_i h
          refine .invalid (Memory.treeAt_iff.mpr slot) ?_
          intro b hb ok; exact h (by simp [hb, Memory.classAllowed_iff.mp ok])

/-- [expr.new]/23 and CWG 2721. The guard precedes every argument
    evaluation, including all the alternative constructor schedules. -/
def classPlacement (p : Program) (i : Info) (m : Memory) (id name : String)
    (e : Expr) (k : Code) (vs : Stack) : State :=
  selectClass p i m id name fun key =>
    applyClass p i m key .reserve fun mid =>
      .live (.eval e :: .commitClass i key :: k) vs mid

theorem classPlacement_iff {id : String} :
    ClassPlacement p i m id name e k vs t ↔ classPlacement p i m id name e k vs = t :=
  classSelection_iff fun _ _ => classUpdate_iff

def explicitDestruction (p : Program) (i : Info) (m : Memory) (k : Code)
    (vs : Stack) (key : ClassKey) : State :=
  match m.beginDestruction (.loc key.addr) with
  | .error f => checked i (.error f)
  | .ok during => explicitBody p i key k vs during

theorem explicitDestruction_iff :
    ExplicitDestruction p i m k vs key t ↔ explicitDestruction p i m k vs key = t := by
  constructor
  · intro h; cases h with
    | call h | error h => simp [explicitDestruction, h]
  · rintro rfl
    unfold explicitDestruction
    cases h : m.beginDestruction (.loc key.addr) with
    | ok _ => exact .call h
    | error _ => exact .error h

theorem endClass_iff {id : String} :
    ClassSelection p i m id name (ExplicitDestruction p i m k vs) t ↔
      selectClass p i m id name (explicitDestruction p i m k vs) = t :=
  classSelection_iff fun _ _ => explicitDestruction_iff

def launchCtor (p : Program) (i : Info) (ctor : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) (z : Bool) : State :=
  match replacementSite k with
  | none => constructObject p i ctor order k vs m z
  | some key => applyClass p i m key (.start z) (rebuildBody p i ctor order k vs key)

theorem launchCtor_iff :
    LaunchCtor p i ctor order k vs m z t ↔ launchCtor p i ctor order k vs m z = t := by
  constructor
  · intro h
    cases h with
    | fresh h => simp [launchCtor, h]
    | replace h step => simp [launchCtor, h, classUpdate_iff.mp step]
  · rintro rfl
    unfold launchCtor
    cases h : replacementSite k with
    | none => exact .fresh h
    | some key => exact .replace h (classUpdate_iff.mpr rfl)

def autoDestroy (p : Program) (d : String) (obj : Value) (k : Code) (vs : Stack) (m : Memory) : State :=
  match missingReplacement m obj with
  | none => destroyObject p d obj k vs m
  | some loc => .final (.fault (.ub s!"{loc}: destruction outside its lifetime"))

theorem autoDestroy_iff :
    AutomaticDestruction p d obj k vs m t ↔ autoDestroy p d obj k vs m = t := by
  constructor
  · intro h; cases h with
    | ordinary h | missing h => simp [autoDestroy, h]
  · rintro rfl
    unfold autoDestroy
    cases h : missingReplacement m obj with
    | none => exact .ordinary h
    | some _ => exact .missing h

end Theseus
