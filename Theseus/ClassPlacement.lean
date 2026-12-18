import Theseus.NestedSlot
import Theseus.MemberCleanup

namespace Theseus

/-- Selection checks both the owning declaration and its lexical exit.
    It does not require the old object to still be live. -/
inductive ClassSelection (p : Program) (i : Info) (m : Memory) (id name : String)
    (next : ClassKey → State → Prop) : State → Prop where
  | found : Memory.ClassTarget p m id name key → next key t →
      ClassSelection p i m id name next t
  | nested : Memory.NestedTarget p m id name key → next key t →
      ClassSelection p i m id name next t
  | missing : (∀ key, ¬Memory.ClassTarget p m id name key) →
      (∀ key, ¬Memory.NestedTarget p m id name key) →
      ClassSelection p i m id name next
        (checked i (.error (.unsupported "expected a complete automatic class object")))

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

inductive NestedUpdate (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (op : Memory.ClassAction) (next : Memory → State) : State → Prop where
  | changed : Memory.NestedSlot p m key.id key.name key ids →
      Memory.TreeTransition m key ids op (.ok out) → NestedUpdate p i m key op next (next out)
  | failed : Memory.NestedSlot p m key.id key.name key ids →
      Memory.TreeTransition m key ids op (.error f) →
      NestedUpdate p i m key op next (checked i (.error f))
  | stale : (∀ ids, ¬Memory.NestedSlot p m key.id key.name key ids) →
      NestedUpdate p i m key op next (checked i (.error (.unsupported "invalid class destination")))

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

/-- A continuation always revalidates its destination. Constructor code
    and cleanup of argument temporaries can change the surrounding store. -/
inductive ClassUpdate (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (op : Memory.ClassAction) (next : Memory → State) : State → Prop where
  | changed : Memory.ClassSlot p m key.id key.name key →
      Memory.ClassTransition m key op (.ok out) → ClassUpdate p i m key op next (next out)
  | failed : Memory.ClassSlot p m key.id key.name key →
      Memory.ClassTransition m key op (.error f) →
      ClassUpdate p i m key op next (checked i (.error f))
  | tree : ¬Memory.ClassSlot p m key.id key.name key →
      NestedUpdate p i m key op next t → ClassUpdate p i m key op next t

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

inductive ClassRetirement (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (k : Code) (vs : Stack) : State → Prop where
  | flat : Memory.ClassSlot p m key.id key.name key →
      ClassUpdate p i m key (.retire i.atLoc) (fun out => .live k vs out) t →
      ClassRetirement p i m key k vs t
  | nested : Memory.NestedSlot p m key.id key.name key ids →
      m.blocks[key.addr.block]? = some (some b) →
      Memory.AllowedClassAction b.phase (.retire i.atLoc) →
      MemberCleanup m b.fields (.finishClass i key :: k) code →
      ClassRetirement p i m key k vs (.live code vs m)
  | invalid : Memory.NestedSlot p m key.id key.name key ids →
      (∀ b, m.blocks[key.addr.block]? = some (some b) →
        ¬Memory.AllowedClassAction b.phase (.retire i.atLoc)) →
      ClassRetirement p i m key k vs (checked i (.error (.unsupported "invalid class lifetime transition")))
  | stale : ¬Memory.ClassSlot p m key.id key.name key →
      (∀ ids, ¬Memory.NestedSlot p m key.id key.name key ids) →
      ClassRetirement p i m key k vs (checked i (.error (.unsupported "invalid class destination")))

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

abbrev ClassPlacement (p : Program) (i : Info) (m : Memory) (id name : String)
    (e : Expr) (k : Code) (vs : Stack) :=
  ClassSelection p i m id name fun key =>
    ClassUpdate p i m key .reserve fun mid =>
      .live (.eval e :: .commitClass i key :: k) vs mid

theorem classPlacement_iff {id : String} :
    ClassPlacement p i m id name e k vs t ↔ classPlacement p i m id name e k vs = t :=
  classSelection_iff fun _ _ => classUpdate_iff

/-- [class.dtor]/14–15,19, [basic.life]/1. Use the existing destructor body
    with a retaining continuation. A flat class has no member destructors
    to invoke between the end of the body and retirement of its fields. -/
def explicitBody (p : Program) (i : Info) (key : ClassKey) (k : Code)
    (vs : Stack) (during : Memory) : State :=
  let tail := if p.funcs.any (fun f => f.name == key.dtor && f.nonThrowing)
    then Instr.barrier :: .push .unit :: k else .push .unit :: k
  let next := Instr.retireClass i key :: tail
  if key.dtor.isEmpty then .live next vs during
  else checked i (enterFunction p key.dtor [.ptr key.addr] (.drop :: next) vs during)

inductive ExplicitDestruction (p : Program) (i : Info) (m : Memory) (k : Code)
    (vs : Stack) (key : ClassKey) : State → Prop where
  | call : m.beginDestruction (.loc key.addr) = .ok during →
      ExplicitDestruction p i m k vs key (explicitBody p i key k vs during)
  | error : m.beginDestruction (.loc key.addr) = .error f →
      ExplicitDestruction p i m k vs key (checked i (.error f))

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

def replacementSite : Code → Option ClassKey
  | .commitClass _ key :: _ => some key
  | _ => none

/-- A fresh constructor reserves its fields and registers its own exit.
    A replacement reuses each field and returns to the existing commit
    instruction. In particular it never registers a second destructor. -/
def rebuildBody (p : Program) (i : Info) (ctor : String) (order : List Nat)
    (k : Code) (vs : Stack) (key : ClassKey) (m : Memory) : State :=
  checked i do
    unless i.ty == .record key.name do throw (.unsupported "different placement class")
    let some r := p.records.find? (·.name == key.name) | throw (.unsupported "missing class definition")
    let (args, rest) := gather order vs
    constructorBody p i ctor r (.loc key.addr) args rest k m

inductive LaunchCtor (p : Program) (i : Info) (ctor : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) (z : Bool) : State → Prop where
  | fresh : replacementSite k = none →
      LaunchCtor p i ctor order k vs m z (constructObject p i ctor order k vs m z)
  | replace : replacementSite k = some key →
      ClassUpdate p i m key (.start z) (rebuildBody p i ctor order k vs key) t →
      LaunchCtor p i ctor order k vs m z t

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

/-- [basic.life]/9. Missing replacement is diagnosed at the implicit
    call, after more recently completed locals have finished cleanup. -/
def missingReplacement (m : Memory) : Value → Option String
  | .loc a => m.blocks[a.block]?.join.bind (·.owedAt)
  | _ => none

inductive AutomaticDestruction (p : Program) (d : String) (obj : Value)
    (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | ordinary : missingReplacement m obj = none →
      AutomaticDestruction p d obj k vs m (destroyObject p d obj k vs m)
  | missing : missingReplacement m obj = some loc →
      AutomaticDestruction p d obj k vs m
        (.final (.fault (.ub s!"{loc}: destruction outside its lifetime")))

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
