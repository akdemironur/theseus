import Theseus.Operators

namespace Theseus

/-- A declaration identifies a virtual interface. Method keys contain the
    signature used for overriding, and mangled names select individual bodies. -/
def virtualKey (p : Program) (callee : String) : Checked String := do
  let some (key, _) := p.records.findSome? (fun r => r.virtuals.find? (·.2 == callee))
    | throw (.unsupported "missing virtual method declaration")
  return key

def baseEdges (r : Record) : List (String × Bool) :=
  r.fields.filterMap fun f => do
    let .record name := f.ty | none
    if f.id == "base:" ++ name then return (name, false)
    guard (f.id == "virtual:" ++ name)
    return (name, true)

abbrev BasePath := List (String × Bool)

/-- A record lists all its virtual bases, including indirect ones. Only the
    top lookup needs shared edges. Below that, follow each subobject's own
    nonvirtual children. A proper intermediate must itself derive from the
    shared target. Clang has already checked unambiguous conversion. -/
def supportingBases (p : Program) (target : String) (shared : Bool) (r : Record) :
    List ((String × Bool) × Record) :=
  (baseEdges r).filterMap fun edge => do
    guard (shared || !edge.2)
    let base ← p.records.find? (·.name == edge.1)
    guard ((baseEdges base).contains (target, true))
    return (edge, base)

/-- Inductive paths through the proper ancestors of a virtual base.
    The depth bound comes from the finite acyclic class hierarchy. -/
inductive Supports (p : Program) (target : String) : Nat → Bool → Record → BasePath → Prop where
  | direct : (edge, b) ∈ supportingBases p target shared r →
      Supports p target (n+1) shared r [edge]
  | indirect : (edge, b) ∈ supportingBases p target shared r →
      Supports p target n false b path → Supports p target (n+1) shared r (edge :: path)

def sourceClass (p : Program) (m : Memory) (v : Value) (pre : BasePath) : Option Record := do
  let src ← (m.baseCast pre v).toOption
  let cls ← (m.recordName src).toOption
  p.records.find? (·.name == cls)

/-- [class.cdtor]/3. A nonvirtual projection checks each intermediate
    as the next source. A virtual hop can skip whole branches of the
    static source. Require every such branch, relative to that source.
    A null pointer has no subobjects and contributes no obligations. -/
inductive RequiredBase (p : Program) (m : Memory) (v : Value) (path : BasePath) :
    BasePath → Prop where
  | via : ((name, true), i) ∈ path.zipIdx →
      sourceClass p m v (path.take i) = some r →
      Supports p name p.records.length true r route →
      RequiredBase p m v path (path.take i ++ route)

/-- A projected subobject must itself be a valid source. Merely
    designating its reserved storage is insufficient. -/
def ActiveBase (m : Memory) (v : Value) (path : BasePath) : Prop :=
  ∃ w name, m.baseCast path v = .ok w ∧ m.recordName w = .ok name

/-- Enumerate the *actual* receiver subobjects along paths ending at the
    statically selected receiver. Repeated nonvirtual bases are distinct.
    All routes to a virtual base resolve to a single location. -/
def pathsTo (p : Program) (m : Memory) (target : Value) : Nat → Value → List (List Value)
  | 0, _ => []
  | n+1, v =>
    if v == target then [[v]] else
    match (m.recordName v).toOption.bind (fun name => p.records.find? (·.name == name)) with
    | none => []
    | some r =>
      (baseEdges r).flatMap fun edge =>
        match m.baseCast [edge] v with
        | .error _ => []
        | .ok sub => (pathsTo p m target n sub).map (v :: ·)

/-- Pick the declaration whose declaring subobject is derived from every
    competing candidate. Clang has already checked uniqueness statically. -/
def resolveVirtual (p : Program) (m : Memory) (phase staticObj : Value)
    (key : String) : Checked (String × Value) := do
  let depth := p.records.length + 1
  let paths := pathsTo p m staticObj depth phase
  if paths.isEmpty then throw (.ub "virtual call outside the active construction branch")
  let candidates := paths.filterMap fun path => path.findSome? fun v => do
    let name ← (m.recordName v).toOption
    let r ← p.records.find? (·.name == name)
    let fn ← r.virtuals.lookup key
    return (fn, v)
  let some winner := candidates.find? (fun (_, v) =>
    candidates.all fun (_, w) => !(pathsTo p m w depth v).isEmpty)
    | throw (.unsupported "no unique final overrider")
  unless p.funcs.any (·.name == winner.1) do throw (.ub "pure virtual call")
  return winner

/-- A virtual destructor selects the complete object. Deletion through a
    nonvirtual base is invalid even when the two addresses would coincide. -/
def deletionPointer (p : Program) (m : Memory) (ptr : Value) : Checked Value := do
  if ptr == .ptr .null then return ptr
  -- Scalar new and invalid pointers still pass through the ordinary checks.
  let .ok true := m.isBaseSubobject ptr | return ptr
  let name ← m.recordName ptr
  let some r := p.records.find? (·.name == name) | throw (.unsupported "missing base definition")
  unless r.virtualDtor do throw (.ub "delete through a nonvirtual base")
  m.address (← m.mostDerived ptr)

end Theseus
