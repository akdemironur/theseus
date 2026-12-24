import Theseus.Cleanup

/-! Placement, destruction and replacement in existing storage. -/

namespace Theseus

/-- [basic.life]/1, [expr.new]/22–23 and CWG 2721. The reserved global
    placement operator returns the designated address. Reuse precedes
    evaluation of the new-initializer, which can itself throw. If it is
    absent, vacuous initialization starts a lifetime with no value to read. -/
inductive Placement (i : Info) (x : String) (k : Code) (vs : Stack) (m : Memory) :
    Option Expr → State → Prop where
  | reserve : Memory.SelectedTransition m x .reuse (.ok (owner, mid, a)) →
      Placement i x k vs m (some e) (.live (.eval e :: .commitPlacement i owner a :: k) vs mid)
  | vacuous : Memory.SelectedTransition m x .reuse (.ok (owner, mid, a)) →
      Placement i x k vs m none
        (.live (.initLocal i ⟨owner, .int, false⟩ a :: .push (.ptr a) :: k) (.uninit :: vs) mid)
  | failure : Memory.SelectedTransition m x .reuse (.error f) →
      Placement i x k vs m e (checked i (.error f))

/-- [expr.new]/25 and [new.delete.placement]. The matching global
    placement delete releases no storage. The failed object has no
    destructor or value to publish. -/
inductive PlacementAbort (i : Info) (x : String) (a : Addr) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | cancel : Memory.CancelPlacement m x a (.ok out) →
      PlacementAbort i x a k vs m (.live k vs out)
  | failure : Memory.CancelPlacement m x a (.error f) →
      PlacementAbort i x a k vs m (checked i (.error f))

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

inductive NestedUpdate (p : Program) (i : Info) (m : Memory) (key : ClassKey)
    (op : Memory.ClassAction) (next : Memory → State) : State → Prop where
  | changed : Memory.NestedSlot p m key.id key.name key ids →
      Memory.TreeTransition m key ids op (.ok out) → NestedUpdate p i m key op next (next out)
  | failed : Memory.NestedSlot p m key.id key.name key ids →
      Memory.TreeTransition m key ids op (.error f) →
      NestedUpdate p i m key op next (checked i (.error f))
  | stale : (∀ ids, ¬Memory.NestedSlot p m key.id key.name key ids) →
      NestedUpdate p i m key op next (checked i (.error (.unsupported "invalid class destination")))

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

abbrev ClassPlacement (p : Program) (i : Info) (m : Memory) (id name : String)
    (e : Expr) (k : Code) (vs : Stack) :=
  ClassSelection p i m id name fun key =>
    ClassUpdate p i m key .reserve fun mid =>
      .live (.eval e :: .commitClass i key :: k) vs mid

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

end Theseus
