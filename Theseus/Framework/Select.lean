import Theseus.Declarations
import Theseus.Header

/-! Lookup certificates for the deep embedding. Source labels narrow a query.
The resulting key must select an actual definition in the given program. -/
namespace Theseus.Framework

structure Definition (p : Program) where
  key : String
  fn : Func
  found : p.funcs.find? (·.name == key) = some fn

structure Layout (p : Program) where
  owner : String
  record : Record
  found : p.records.find? (·.name == owner) = some record

structure Member (p : Program) where
  layout : Layout p
  slot : Nat
  field : Param
  position : layout.record.fields[slot]? = some field
  found : layout.record.fields.find? (·.id == field.id) = some field

variable {h p : Program}

theorem Definition.name (d : Definition p) : d.fn.name = d.key := by
  have success := List.find?_some d.found
  exact eq_of_beq success

theorem Layout.name (d : Layout p) : d.record.name = d.owner := by
  have success := List.find?_some d.found
  exact eq_of_beq success

def Definition.link (d : Definition h) (l : Header.Linked h p) : Definition p :=
  ⟨d.key, d.fn, l.function d.found⟩

theorem Definition.constant (d : Definition h) (l : Header.Linked h p) :
    h.constantFns.contains d.key = p.constantFns.contains d.key := l.constant d.found

def Layout.link (r : Layout h) (l : Header.Linked h p) : Layout p :=
  ⟨r.owner, r.record, l.record r.found⟩

def Member.link (m : Member h) (l : Header.Linked h p) : Member p :=
  ⟨m.layout.link l, m.slot, m.field, m.position, m.found⟩

/-- The modeled part of a signature excludes unstable IDs. Exact keys retain
overload distinctions erased by the target type representation. -/
structure Signature where
  params : List (Ty × Bool)
  result : Ty
  nonThrowing : Bool
  constant : Bool
  deriving Repr, DecidableEq

def Definition.signature (d : Definition p) : Signature :=
  ⟨d.fn.params.map (fun x => (x.ty, x.isRef)), d.fn.result, d.fn.nonThrowing,
    p.constantFns.contains d.key⟩

theorem Definition.signature_link (d : Definition h) (l : Header.Linked h p) :
    (d.link l).signature = d.signature := by
  unfold signature link
  rw [d.constant l]

/-- A checked signature includes the synthetic receiver, when present. -/
def Definition.check (d : Definition p) (s : Signature) :
    Except (List String) {x : Definition p // x.signature = s} :=
  if e : d.signature = s then .ok ⟨d, e⟩
  else .error ["incompatible modeled signature for", d.key]

def definition (p : Program) (key : String) : Except (List String) (Definition p) := do
  match e : p.funcs.find? (·.name == key) with
  | none => throw ["no matching definition for", key]
  | some fn =>
    unless (p.funcs.filter (·.name == key)).length == 1 do
      throw ["duplicate definition for", key]
    return ⟨key, fn, e⟩

def layout (p : Program) (owner : String) : Except (List String) (Layout p) := do
  unless (p.records.filter (·.name == owner)).length == 1 do
    throw ["expected exactly one record named", owner]
  match e : p.records.find? (·.name == owner) with
  | some r => return ⟨owner, r, e⟩
  | none => throw ["missing record", owner]

def destructor (r : Layout p) :
    Except (List String) {d : Definition p // r.record.dtor = some d.key} := do
  let some key := r.record.dtor | throw ["no destructor key for", r.owner]
  let d ← definition p key
  if e : r.record.dtor = some d.key then return ⟨d, e⟩
  else throw ["inconsistent destructor key for", r.owner]

def Layout.member (r : Layout p) (slot : Nat) : Except (List String) (Member p) := do
  match e : r.record.fields[slot]? with
  | none => throw ["no field at that slot of", r.owner]
  | some field =>
    unless (r.record.fields.filter (·.id == field.id)).length == 1 do
      throw ["ambiguous field ID in", r.owner]
    if eq : r.record.fields.find? (·.id == field.id) = some field then
      return ⟨r, slot, field, e, eq⟩
    else throw ["inconsistent field lookup in", r.owner]

inductive Target where
  | free (name : String)
  | method (owner name : String)
  | constructor (owner : String)
  | destructor (owner : String)
  deriving Repr

private abbrev Decl := String × String × String × String

private def choices (target : Target) (row : String × List Decl) : List Decl :=
  match row.2 with
  | [] => []
  | (kind, name, key, ty) :: rest =>
    match target with
    | .free spelling =>
      if kind == "FunctionDecl" && name == spelling then [(kind, name, key, ty)] else []
    | .method owner spelling =>
      if kind == "CXXRecordDecl" && name == owner then
        rest.filter fun d => d.1 == "CXXMethodDecl" && d.2.1 == spelling
      else []
    | .constructor owner | .destructor owner =>
      let tag := match target with
        | .constructor _ => "CXXConstructorDecl"
        | _ => "CXXDestructorDecl"
      if kind == "CXXRecordDecl" && name == owner then rest.filter (·.1 == tag) else []

/-- Match the compiler's full type spelling, including cv/ref and exception
qualifiers. A key can further distinguish equally typed specializations. -/
def select (table : Declarations p) (target : Target) (signature : Option String := none)
    (key : Option String := none) : Except (List String) (Definition p) := do
  let all := (table.files.flatMap (choices target)).eraseDups
  let available := all.filter fun (_, _, name, _) => p.funcs.any (·.name == name)
  let matches' := available.filter fun (_, _, name, ty) =>
    (signature.all (· == ty)) && (key.all (· == name))
  let label := match target with
    | .free n | .method _ n | .constructor n | .destructor n => n
  let describe := fun ds : List Decl => ds.flatMap fun (_, _, name, ty) => [ty, name]
  match matches' with
  | [] => throw (["no matching definition for", label, "available"] ++ describe available)
  | [(_, _, name, _)] =>
    let d ← definition p name
    match target with
    | .free _ => return d
    | .method owner _ | .constructor owner | .destructor owner =>
      let r ← layout p owner
      unless d.fn.params.head? == some ⟨"this", .ptr (.record owner), false⟩ do
        throw ["incompatible receiver for", name]
      if let .destructor _ := target then
        unless r.record.dtor == some d.key do throw ["wrong destructor for", owner]
      return d
  | _ => throw (["ambiguous definition", label, "candidates"] ++ describe matches')

/-- The header translator places base slots before ordinary fields. The
machine fact refers to the actual field, its position and its normalized ID. -/
def field (table : Declarations p) (owner spelling : String) : Except (List String) (Member p) := do
  let r ← layout p owner
  let fields := table.files.flatMap fun row =>
    match row.2 with
    | ("CXXRecordDecl", name, _, _) :: ds =>
      if name == owner then ds.filter (·.1 == "FieldDecl") else []
    | _ => []
  let [(_, idx)] := fields.zipIdx.filter (fun (d, _) => d.2.1 == spelling)
    | throw ["expected one field", owner, spelling]
  let baseCount := (r.record.fields.takeWhile (fun f =>
    f.id.startsWith "base:" || f.id.startsWith "virtual:")).length
  unless baseCount + fields.length == r.record.fields.length do
    throw ["field count mismatch for", owner]
  r.member (baseCount + idx)

/-- Only successful computations can become terms. -/
def accepted {α : Type} : Except (List String) α → Bool
  | .ok _ => true
  | .error _ => false

def checked {α : Type} (r : Except (List String) α) (ok : accepted r = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

end Theseus.Framework
