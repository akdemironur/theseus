import Theseus.GuardOrder
import Theseus.UnionData
import Theseus.Float
import Std.Data.TreeMap

namespace Theseus

/-- Allocation identity and element index. Zero is reserved for null. -/
structure Addr where
  block : Nat
  index : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def Addr.null : Addr := ⟨0, 0⟩

/-- A glvalue identifies an object. Its address as a prvalue has a different tag. -/
inductive Value where
  | num (n : Int)
  | fp (format : FP.Format) (bits : Nat)
  | ptr (a : Addr)
  | loc (a : Addr)
  | unit
  | uninit
  | list (items : List Value)
  deriving Repr, Inhabited

/- Explicit nested recursion keeps equality reducible in kernel proofs. -/
mutual
  def Value.same : Value → Value → Bool
    | .num a, .num b => a == b
    | .fp f a, .fp g b => f == g && a == b
    | .loc a, .loc b | .ptr a, .ptr b => a == b
    | .unit, .unit | .uninit, .uninit => true
    | .list as, .list bs => Value.sameList as bs
    | _, _ => false
  def Value.sameList : List Value → List Value → Bool
    | [], [] => true
    | a :: as, b :: bs => a.same b && Value.sameList as bs
    | _, _ => false
end

instance : BEq Value := ⟨Value.same⟩

/-- [dcl.init] Zero-initializing a scalar uses its own type's zero value. -/
def zero : Ty → Value
  | .ptr _ => .ptr .null
  | .float32 => .fp .binary32 0
  | .float64 => .fp .binary64 0
  | _ => .num 0

inductive Fault where
  | ub (msg : String)
  | unsupported (msg : String)
  | assertion (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Storage where
  | auto
  | member
  | exception
  | dynamic (isArray : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- [basic.life]/1, [class.cdtor]. Ownership and construction are independent.
    An ended subobject can still occupy storage. A tombstone marks release. -/
inductive Phase where
  | reserved | constructing | live | destroying | ended
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Data members have a stable destination from the outset. A reference
    binds a separate referent and a base binds its adjusted subobject. -/
structure Member where
  id : String
  isRef : Bool
  binding : Option Addr
  offset : Nat
  deriving Repr, Inhabited

/-- Sparse default values avoid allocating host memory for every element of new T[n]. -/
structure Block where
  storage : Storage
  phase : Phase := .live
  /-- Only a complete automatic declaration gives this authority.
      Array elements, parameters, references and temporaries do not. -/
  localDecl : Option String := none
  /-- Source of a missing nontrivial automatic object. Check the obligation
      only when its scheduled destructor would actually run ([basic.life]/9). -/
  owedAt : Option String := none
  /-- Successive objects in one storage slot have distinct identities. -/
  generation : Nat := 0
  ty : Option Ty := none
  size : Nat
  fill : Value
  cells : Std.TreeMap Nat Value
  /-- During explicit scalar array initialization only the first n cells
      have begun their lifetimes. Rows inherit this state when allocated. -/
  scalarPrefix : Option Nat := none
  /-- A union's overlapping variants share one scalar payload. They have
      no independently addressable blocks in this fragment. -/
  variants : Option UnionData := none
  fields : List Member := []
  /-- Parent identity and LP64 byte offset inside that parent. -/
  position : Option (Nat × Nat) := none
  destructor : Option String := none
  recordBytes : Nat := 0
  /-- The completed array prefix, in construction order. -/
  elements : Option (Array Addr) := none
  /-- A constructor may use this before its element joins the completed prefix. -/
  pending : Option Addr := none
  /-- Canonical pointer to this element within its enclosing array. -/
  arraySite : Option Addr := none
  /-- Taking the address of a row selects its slot in the outer array.
      Decaying that same row selects its first element instead. -/
  rowSite : Option Addr := none
  /-- A non-row array has a singleton enclosing extent for unary address-of.
      The view is created on demand and expires with its backing array. -/
  whole : Option Addr := none
  /-- Base subobjects share the class root. A member object or array element
      starts its own inheritance hierarchy, even though it has an owner. -/
  derivedRoot : Option Addr := none
  /-- Preliminary zero-initialization of this storage applies also to
      as-yet-unconstructed class subobjects, including array elements. -/
  zeroed : Bool := false
  deriving Repr, Inhabited

structure Scope where
  names : List (String × Addr) := []
  constants : List String := []
  constantStart : Option Nat := none
  owned : List Nat := []
  /-- Complete temporaries marked by the current declaration. Still
      destroyed here on failure until the whole initializer succeeds. -/
  extended : List Nat := []
  exits : List (String × Value) := []
  deriving Repr, Inhabited

structure Memory where
  /-- Index zero and expired objects have no live block. Never reuse an index. -/
  blocks : Array (Option Block) := #[none]
  scopes : List Scope := [{}]
  deriving Repr, Inhabited

/-- The opaque exception object for a failed ordinary array bound check
    [expr.new]/9.6.2. It does not depend on a user record declaration. -/
abbrev lengthExceptionTy : Ty := .record "std::bad_array_new_length"

namespace Memory

/-- A constant initializer has a private store. It can read earlier constant
    declarations and use objects created during its own evaluation. -/
def constantContext (m : Memory) : Memory :=
  let constants := m.scopes.map fun s =>
    { names := s.names.filter (fun (id, _) => s.constants.contains id),
      constants := s.constants : Scope }
  { m with scopes := { constantStart := some m.blocks.size } :: constants }

def constantFloor (m : Memory) : Option Nat := m.scopes.findSome? (·.constantStart)

def inConstant (m : Memory) : Bool := m.constantFloor.isSome

theorem constantContext_active (m : Memory) : m.constantContext.inConstant = true := by
  simp [constantContext, inConstant, constantFloor]

def enter (m : Memory) : Memory := { m with scopes := {} :: m.scopes }

/-- In a well-formed store a path of owned subobjects cannot repeat a block.
    The size bound also makes cleanup total on arbitrary malformed states. -/
def retire : Nat → Array (Option Block) → Nat → Array (Option Block)
  | 0, blocks, _ => blocks
  | fuel + 1, blocks, id =>
    match blocks[id]? with
    | none | some none => blocks
    | some (some b) =>
      let bs := blocks.setIfInBounds id none
      let bs := match b.whole with
        | none => bs
        | some view => bs.setIfInBounds view.block none
      -- The pending element owns storage even when its constructor
      -- throws. It never joins the prefix of destructor obligations.
      let elements := b.elements.getD #[]
      let allocated := match b.pending with
        | none => elements
        | some a => elements.push a
      let bs := allocated.foldl (fun bs a => retire fuel bs a.block) bs
      b.fields.foldl (fun bs f =>
        match f.binding with
        | some a => if f.isRef then bs else retire fuel bs a.block
        | none => bs) bs

def expire (m : Memory) (id : Nat) : Memory :=
  { m with blocks := retire m.blocks.size m.blocks id }

/-- Only complete storage owned by the scope expires. A failed member
    initializer may have a provisional cleanup entry in this scope, but
    storage is released with its complete object [basic.stc.inherit]/1. -/
def leave (m : Memory) : Memory :=
  match m.scopes with
  | [] => m
  | s :: rest =>
    s.owned.foldl (fun (mem : Memory) (id : Nat) =>
      match mem.blocks[id]? with
      | some (some {storage := .member, ..}) => mem
      | _ => mem.expire id) { m with scopes := rest }

/-- End the synthetic receiver binding, retaining caller-owned temporaries. -/
def endReceiver (m : Memory) : Memory :=
  match m.scopes with
  | s :: rest =>
    match s.names with
    | ("this", a) :: names =>
      let s := {s with names, owned := s.owned.erase a.block}
      expire {m with scopes := s :: rest} a.block
    | _ => m
  | _ => m

def lookup (m : Memory) (id : String) : Except Fault Value := do
  let some a := m.scopes.findSome? (fun s => s.names.lookup id)
    | throw (.unsupported s!"no active declaration for {id}")
  return .loc a

def storageAt (m : Memory) (a : Addr) : Except Fault Block :=
  if a.block = 0 then .error (.ub "null pointer")
  else match m.blocks[a.block]? with
  | some (some b) => .ok b
  | _ => .error (.ub "object outside its lifetime")

def element (m : Memory) (a : Addr) : Except Fault Block :=
  match m.storageAt a with
  | .error f => .error f
  | .ok b =>
    if a.index < b.size then .ok b else .error (.ub "out-of-bounds access")

/-- A scalar array has one storage block and distinct cell lifetimes. A
    completed prefix can already be used while the array is constructing. -/
def cellPhase (b : Block) (index : Nat) : Phase :=
  match b.scalarPrefix with
  | some n => if index < n then .live else .reserved
  | none => b.phase

def accessFault (b : Block) (index : Nat) : Option Fault :=
  if cellPhase b index = .live then none
  else if b.scalarPrefix.isSome then some (.ub "array element outside its lifetime")
  else some (.ub "object outside its lifetime")

/-- Inspect the lifetime of an allocation independently of its contents.
    Null and unallocated identities have no phase. A retired block stays ended. -/
def phaseAt (m : Memory) (id : Nat) : Option Phase :=
  if id = 0 then none else (m.blocks[id]?).map fun b => (b.map Block.phase).getD .ended

def load (m : Memory) (v : Value) : Except Fault Value :=
  match v with
  | .loc a =>
    match m.element a with
    | .error f => .error f
    | .ok b =>
      if let some f := accessFault b a.index then .error f
      else
        match b.cells.getD a.index b.fill with
        | .uninit => .error (.ub "read of indeterminate value")
        | x => .ok x
  | _ => .error (.unsupported "load requires a glvalue")

def modifiable (m : Memory) (v : Value) : Except Fault Unit := do
  if let some limit := m.constantFloor then
    if let .loc a := v then
      if a.block < limit then throw (.unsupported "constant evaluation modifies an earlier object")

def write (m : Memory) (loc val : Value) : Except Fault Memory :=
  match loc with
  | .loc a =>
    match m.element a with
    | .error f => .error f
    | .ok b =>
      if let some f := accessFault b a.index then .error f
      else
        let b' := { b with cells := b.cells.insert a.index val }
        .ok { m with blocks := m.blocks.setIfInBounds a.block (some b') }
  | _ => .error (.unsupported "store requires a glvalue")

private def name (m : Memory) (id : String) (a : Addr) (owns : Bool) :
    Except Fault Memory := do
  let s :: rest := m.scopes | throw (.unsupported "binding outside scope")
  let s' := { s with
    names := (id, a) :: s.names
    owned := if owns then a.block :: s.owned else s.owned }
  return { m with scopes := s' :: rest }

/-- The upper bounds leave enough room for a reversible signed LP64 integer token. -/
def reserve (m : Memory) (kind : Storage) (size : Nat) (vs : List Value)
    (fill : Value) (ty : Option Ty := none)
    (position : Option (Nat × Nat) := none) (phase : Phase := .live)
    (localDecl : Option String := none) (scalarPrefix : Option Nat := none) :
    Except Fault (Memory × Addr) := do
  if size >= 2^32 || m.blocks.size >= 2^31 then
    throw (.unsupported "abstract allocation limit")
  if vs.length > size then throw (.unsupported "initializer exceeds allocation")
  let cells := Std.TreeMap.ofList (vs.zipIdx.map Prod.swap)
  let b := { storage := kind, ty, size, fill, cells, position, phase, localDecl, scalarPrefix : Block }
  return ({ m with blocks := m.blocks.push (some b) }, ⟨m.blocks.size, 0⟩)

/-- [basic.scope.pdecl]/1. Install the name before evaluating any clause
    or constructor argument. No destructor is registered at reservation. -/
def reserveLocal (m : Memory) (x : Param) : Except Fault (Memory × Addr) := do
  let owner := if x.isRef then none else some x.id
  let (m, a) ← m.reserve .auto 1 [] .uninit (some x.ty) (phase := .reserved)
    (localDecl := owner)
  return (← m.name x.id a true, a)

/-- [basic.scope.pdecl]/1, [basic.life]/1. Bind the array name before
    any element initialization. The caller has selected scalar elements.
    Even a one-element array has no complete scalar declaration authority. -/
def reserveLocalArray (m : Memory) (id : String) (t : Ty) (n : Nat) :
    Except Fault (Memory × Addr) := do
  let (m, a) ← m.reserve .auto n [] .uninit (some t)
    (phase := .constructing) (scalarPrefix := some 0)
  return (← m.name id a true, a)

/-- A store in the initializing continuation starts this scalar's lifetime.
    An ordinary assignment has no such authority. -/
def initScalar (m : Memory) (a : Addr) (v : Value) : Except Fault Memory := do
  let b ← m.element a
  unless a.index = 0 ∧ b.size = 1 ∧ b.phase = .reserved ∧ b.scalarPrefix = none do
    throw (.unsupported "invalid scalar initialization")
  let b := { b with phase := .live, cells := b.cells.insert a.index v }
  return { m with blocks := m.blocks.setIfInBounds a.block (some b) }

def bind (m : Memory) (id : String) (isRef : Bool) (v : Value)
    (ty : Option Ty := none) : Except Fault Memory := do
  if isRef then
    let .loc a := v | throw (.unsupported "reference requires a glvalue")
    let _ ← m.element a
    m.name id a false
  else
    let (m', a) ← m.reserve .auto 1 [v] .uninit ty
    m'.name id a true

/-- [except.throw]. The exception object survives stack unwinding and rethrow,
    independently of the source expression and each handler parameter. -/
def newException (m : Memory) (ty : Ty) (value : Value) : Except Fault (Memory × Value) := do
  match ty, value with
  | .int, .num _ | .uint, .num _ | .bool, .num _ | .long, .num _ | .ulong, .num _ =>
    let (m', a) ← m.reserve .exception 1 [value] .uninit (some ty)
    return (m', .loc a)
  | _, _ => throw (.unsupported "expected integral exception object")

/-- [expr.new]/9, [except.throw]. Invalid runtime bounds create a fresh
    exception object before any array storage or initializer evaluation. -/
def newLengthException (m : Memory) : Except Fault (Memory × Value) := do
  let (m', a) ← m.reserve .exception 1 [] .uninit (some lengthExceptionTy)
  return (m', .loc a)

def endException (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a =>
    match m.blocks[a.block]? with
    | some (some b) => if b.storage == .exception then m.expire a.block else m
    | _ => m
  | _ => m

/-- A scalar temporary occupies one cell. A braced array temporary needs
    the declared extent and the same implicit suffix as a named array. -/
def materialize (m : Memory) (ty : Ty) (val : Value) : Except Fault (Memory × Value) := do
  let s :: rest := m.scopes | throw (.unsupported "temporary outside scope")
  let (m', a) ← match ty, val with
    | .array (.array ..) _, _ | .array (.record _) _, _ =>
      throw (.unsupported "expected a constructed array object")
    | .array t n, .list xs => m.reserve .auto n xs (zero t) (some t)
    | .array .., _ => throw (.unsupported "expected a scalar array initializer")
    | _, _ => m.reserve .auto 1 [val] .uninit (some ty)
  return ({ m' with scopes := { s with owned := a.block :: s.owned } :: rest }, .loc a)

/-- Follow the owner path rather than reference bindings. The byte offset is
    used only for relative comparisons, never for deciding identity. -/
def rootPosition (m : Memory) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, id => do
    let some b ← m.blocks[id]? | none
    let some (parent, offset) := b.position | return (id, 0)
    let (root, start) ← m.rootPosition fuel parent
    return (root, start + offset)

/-- Validate the complete object whose storage belongs to the current
    initializer. A subobject can designate its owner's root. The ownership
    path never follows an arbitrary reference member or function result. -/
def extensionTarget (m : Memory) (obj : Value) :
    Except Fault (Nat × Scope × Scope × List Scope) := do
  let .loc a := obj | throw (.unsupported "lifetime extension requires a glvalue")
  let _ ← m.element a
  let inner :: outer :: rest := m.scopes | throw (.unsupported "no enclosing scope")
  let some (id, _) := m.rootPosition m.blocks.size a.block
    | throw (.unsupported "missing complete object")
  unless inner.owned.contains id do throw (.unsupported "temporary is not owned by this scope")
  return (id, inner, outer, rest)

/-- Materialization alone transfers no ownership. A failed initialization
    must unwind its already constructed temporaries in their original order. -/
def markExtension (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return { m with scopes := {inner with extended := id :: inner.extended} :: outer :: rest }

def movesWith (inner : Scope) (root id : Nat) : Bool :=
  id == root || inner.extended.contains id

def selectedCleanup (selected : Nat → Bool) : String × Value → Bool
  | (_, .loc ⟨id, 0⟩) => selected id
  | _ => false

def cleanupMoves (inner : Scope) (root : Nat) :=
  selectedCleanup (movesWith inner root)

/-- Stable separation by complete object identity. Ownership and actions
    each have their own order, which may differ from reservation order. -/
def moveSelected (m : Memory) (inner outer : Scope) (rest : List Scope)
    (selected : Nat → Bool) : Memory :=
  let (owned, localIds) := inner.owned.partition selected
  let (moves, stays) := inner.exits.partition (selectedCleanup selected)
  let inner' := {inner with owned := localIds, exits := stays, extended := []}
  let outer' := {outer with owned := owned ++ outer.owned, exits := moves ++ outer.exits}
  {m with scopes := inner' :: outer' :: rest}

/-- A named object always brings its own result storage. -/
def promote (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return m.moveSelected inner outer rest (movesWith inner id)

/-- A reference can select an existing object or even a call result.
    Only executed qualifying materializations move, never the borrowed
    address just because it happens to be the value of the initializer. -/
def commitMarked (m : Memory) : Except Fault Memory :=
  match m.scopes with
  | inner :: outer :: rest =>
    .ok (m.moveSelected inner outer rest inner.extended.contains)
  | _ => .error (.unsupported "no enclosing scope")

/-- LP64 sizes and natural alignments for supported scalar fields.
    A reference occupies a pointer slot without creating a referent. -/
private def scalarBytes : Ty → Nat
  | .bool | .uchar => 1
  | .int | .uint | .float32 => 4
  | _ => 8

private def roundUp (n alignment : Nat) := ((n + alignment - 1) / alignment) * alignment

structure Layout where
  size : Nat
  alignment : Nat
  slots : List (Nat × Nat)

private def isVirtualSlot (field : Param) : Bool := field.id.startsWith "virtual:"

def isBaseSlot (field : Param) : Bool :=
  field.id.startsWith "base:" || isVirtualSlot field

private def baseFields (fields : List Param) : List Param := fields.filter (!isVirtualSlot ·)

/-- Follow by-value field types only. Clang rejects cyclic by-value containment.
    References take one pointer slot and never determine the referent's layout. -/
def layout (records : List Record) : Nat → List Param → Except Fault Layout
  | 0, _ => .error (.unsupported "cyclic record layout")
  | fuel + 1, fields => do
    let mut cursor := 0
    let mut alignment := 1
    let mut slots := []
    for f in fields do
      -- A checked empty, potentially overlapping data member has an
      -- identity but consumes no bytes in its owner. The reservation
      -- pass still allocates its own block, epoch and cleanup entry.
      if f.id.startsWith "overlap:" then
        let .record name := f.ty | throw (.unsupported "expected an empty class member")
        let some r := records.find? (·.name == name)
          | throw (.unsupported s!"missing layout for {name}")
        unless !f.isRef && r.fields.isEmpty && r.virtuals.isEmpty && r.dtor.isNone do
          throw (.unsupported "invalid overlapping class member")
        slots := (0, 0) :: slots
        continue
      let (size, align) ← if f.isRef then pure (8, 8) else do
        let (elem, count) := f.ty.arrayShape
        if count == 0 then throw (.unsupported "empty member array")
        match elem with
        | .record name =>
          let some r := records.find? (·.name == name)
            | throw (.unsupported s!"missing layout for {name}")
          let nested ← layout records fuel (if isBaseSlot f then baseFields r.fields else r.fields)
          pure (count * nested.size, nested.alignment)
        | .array .. | .void => throw (.unsupported "unsupported member layout")
        | t => pure (count * scalarBytes t, scalarBytes t)
      let start := roundUp cursor align
      slots := (start, size) :: slots
      alignment := max alignment align
      cursor := start + size
    return ⟨roundUp (max 1 cursor) alignment, alignment, slots.reverse⟩

/-- Byte offsets describe a non-inherited record's fields. Stop at any
    inheritance boundary. No ABI base offsets or tail-padding reuse are assumed. -/
private def comparisonRoot (m : Memory) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, id => do
    let some b ← m.blocks[id]? | none
    if b.derivedRoot.isSome then return (id, 0)
    let some (parent, offset) := b.position | return (id, 0)
    let (root, start) ← m.comparisonRoot fuel parent
    return (root, start + offset)

/-- Only comparisons use byte positions. Arithmetic and access keep the
    original allocation identity, including for a one-past pointer. -/
private def memberPosition (m : Memory) (a : Addr) : Option (Nat × Nat) := do
  let some b ← m.blocks[a.block]? | none
  let (owner, start) ← m.comparisonRoot m.blocks.size a.block
  let ty ← b.ty
  let width := if b.recordBytes > 0 then b.recordBytes else scalarBytes ty
  return (owner, start + a.index * width)

def relative (m : Memory) (a b : Addr) : Option (Nat × Nat) := do
  if a.block == b.block then return (a.index, b.index)
  let (owner, x) ← m.memberPosition a
  let (owner', y) ← m.memberPosition b
  guard (owner == owner')
  return (x, y)

/-- Pointers into different base branches can still represent the same
    address at a one-past boundary. Do not guess in the absence of layout. -/
def uncertainBaseLayout (m : Memory) (a b : Addr) : Bool :=
  match m.blocks[a.block]?, m.blocks[b.block]? with
  | some (some x), some (some y) =>
    if a.index != x.size && b.index != y.size then false
    else match m.rootPosition m.blocks.size a.block, m.rootPosition m.blocks.size b.block with
      | some (root, _), some (root', _) => root == root' && (m.relative a b).isNone
      | _, _ => false
  | _, _ => false

theorem relative_self (m : Memory) (a : Addr) :
    m.relative a a = some (a.index, a.index) := by simp [relative]

/-- Reserve an array without allocating a list proportional to its bound.
    Even before completion, the owner knows the exact prefix to unwind. -/
def reserveArray (m : Memory) (ty : Ty) (size : Nat) (dynamic : Bool)
    (records : List Record := []) : Except Fault (Memory × Value) := do
  let stride ← match ty with
    | .record _ => pure 0  -- The first element supplies its own complete size.
    | .array .. => do
      let row ← layout records (records.length + 1) [⟨"row", ty, false⟩]
      pure row.size
    | _ => throw (.unsupported "expected a class or array element type")
  let s :: rest := m.scopes | throw (.unsupported "array outside scope")
  let (m', a) ← m.reserve (if dynamic then .dynamic true else .auto) size [] .uninit (some ty) (phase := .constructing)
  let b ← m'.storageAt a
  let arrayBlock := { b with elements := some #[], destructor := some "", recordBytes := stride }
  let s' := { s with owned := a.block :: s.owned, exits := ("", .loc a) :: s.exits }
  return ({ blocks := m'.blocks.setIfInBounds a.block (some arrayBlock), scopes := s' :: rest }, .loc a)

private def building (m : Memory) (arr : Value) :
    Except Fault (Addr × Block × Bool × Array Addr) := do
  let .loc a := arr | throw (.unsupported "expected an array object")
  let b ← m.storageAt a
  unless b.phase == .constructing do throw (.unsupported "array is not under construction")
  let dyn := b.storage == .dynamic true
  let some xs := b.elements | throw (.unsupported "expected a record array")
  return (a, b, dyn, xs)

/-- Make the destination visible during the element's constructor. Only its
    eventual registration and attachment count as successful construction. -/
private def prepareElement (m : Memory) (arr : Value) (a : Addr) : Except Fault Memory := do
  let (parent, b, _, xs) ← m.building arr
  let child ← m.element a
  unless b.pending.isNone && xs.size < b.size && child.ty == b.ty do
    throw (.unsupported "invalid array element destination")
  let element := { child with
    storage := .member
    position := some (parent.block, xs.size * child.recordBytes)
    arraySite := some ⟨parent.block, xs.size⟩ }
  let owner := { b with pending := some a, recordBytes := child.recordBytes }
  let blocks := m.blocks.setIfInBounds a.block (some element)
  return { m with blocks := blocks.setIfInBounds parent.block (some owner) }

/-- An array belongs to its enclosing object from the outset. Its elements
    can refer to the same array while initialization is still in progress.
    There is no separate lexical cleanup for the array or its prefix. -/
def reserveMember (m : Memory) (ty : Ty) (pos : Nat × Nat) (bytes : Nat) (zeroed : Bool) :
    Except Fault (Memory × Addr) := do
  match ty with
  | .array elem@(.record _) n | .array elem@(.array ..) n =>
    let phase := match elem.arrayShape.1 with | .record _ => Phase.constructing | _ => .reserved
    let (m, a) ← m.reserve .member n [] .uninit (some elem) (some pos) phase
    let b ← m.storageAt a
    let b := { b with elements := some #[], destructor := some "", zeroed, recordBytes := bytes / n }
    return ({ m with blocks := m.blocks.setIfInBounds a.block (some b) }, a)
  | .array elem n =>
    m.reserve .member n [] (if zeroed then zero elem else .uninit) (some elem) (some pos) .reserved
  | _ => m.reserve .member 1 [] (if zeroed then zero ty else .uninit) (some ty) (some pos) .reserved

/-- Install one subarray. A structural row is owned from the outset, while
    each class leaf array tracks its own independently completed prefix. -/
def addRow (m : Memory) (parent : Addr) (index : Nat) : Except Fault (Memory × Addr × Ty) := do
  let b ← m.storageAt parent
  let some (.array t n) := b.ty | throw (.unsupported "expected subarray type")
  let some rows := b.elements | throw (.unsupported "missing subarray storage")
  unless parent.index == 0 && index == rows.size && index < b.size && n > 0 do
    throw (.unsupported "invalid subarray position")
  let (m, a) ← m.reserveMember (.array t n) (parent.block, index * b.recordBytes) b.recordBytes b.zeroed
  let child ← m.storageAt a
  let phase := if b.phase == .reserved then Phase.reserved
    else if child.phase == .constructing || b.scalarPrefix.isSome then .constructing else .live
  let child := { child with rowSite := some ⟨parent.block, index⟩, scalarPrefix := b.scalarPrefix, phase }
  let blocks := m.blocks.setIfInBounds a.block (some child)
  let outer := { b with elements := some (rows.push a) }
  return ({ m with blocks := blocks.setIfInBounds parent.block (some outer) }, a, .array t n)

def preZeroed (m : Memory) (obj : Value) : Except Fault Bool := do
  let .loc a := obj | throw (.unsupported "expected construction destination")
  return (← m.element a).zeroed

/-- Reserve bases and data members in initialization order. A conversion
    can designate a pending base before its constructor arguments run.
    The inheritance boundary already applies to address comparisons. -/
def record (m : Memory) (fields : List Param) (ty : Option Ty := none)
    (records : List Record := []) (destination : Option Value := none)
    (baseOwner : Option Value := none) (zeroed : Bool := false) (slot : Option Addr := none) :
    Except Fault (Memory × Value) := do
  let s :: rest := m.scopes | throw (.unsupported "object outside scope")
  let root ← match baseOwner with
    | none => pure none
    | some (.loc parent) => do
      let owner ← m.element parent
      pure (some (owner.derivedRoot.getD parent))
    | _ => throw (.unsupported "expected a glvalue for the derived object")
  let fields := if root.isSome then baseFields fields else fields
  let shape ← layout records (records.length + 1) fields
  let (m', a) ← match slot with
    | none => m.reserve .auto 1 [] .uninit ty
    | some a => do
      let b ← m.element a
      unless a.index == 0 && b.phase == .reserved && b.ty == ty &&
          (b.storage == .member || s.owned.contains a.block) do
        throw (.unsupported "invalid class destination")
      pure (m, a)
  let b ← m'.storageAt a
  let (mem, slots) ← (fields.zip shape.slots).foldlM (fun (mem, slots) (f, start, bytes) => do
    if f.isRef then return (mem, ⟨f.id, true, none, start⟩ :: slots)
    let (mem, field) ← mem.reserveMember f.ty (a.block, start) bytes zeroed
    let mem ← if isBaseSlot f then do
      let base ← mem.element field
      let base := { base with derivedRoot := some (root.getD a) }
      pure { mem with blocks := mem.blocks.setIfInBounds field.block (some base) }
    else pure mem
    return (mem, ⟨f.id, false, some field, start⟩ :: slots))
    (m', ([] : List Member))
  let owner := { b with
    phase := .constructing, fields := slots.reverse, recordBytes := shape.size, derivedRoot := root, zeroed }
  let s' := if slot.isSome && b.storage == .auto then s else { s with owned := a.block :: s.owned }
  let mem := { blocks := mem.blocks.setIfInBounds a.block (some owner), scopes := s' :: rest : Memory }
  match destination with
  | none => return (mem, .loc a)
  | some arr => return (← mem.prepareElement arr a, .loc a)

def deref (m : Memory) (p : Value) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "indirection requires a pointer")
  let b ← m.element a
  let some xs := b.elements | return .loc a
  let some elem := if a.index == xs.size then b.pending else xs[a.index]?
    | throw (.ub "array element outside its lifetime")
  let _ ← m.element elem
  return .loc elem

/-- [basic.life]/6–7. An in-bounds glvalue can designate the storage of a
    future class element. Taking its address or binding a reference to it
    does not require reading the object or selecting one of its fields. -/
def designate (m : Memory) (p : Value) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "indirection requires a pointer")
  let b ← m.element a
  if b.phase == .constructing || b.phase == .ended then
    if let some (.record _) := b.ty then
      if let some xs := b.elements then
        if a.index > xs.size || (a.index == xs.size && b.pending.isNone) then
          return .loc a
  m.deref p

/-- Resolve a deferred slot when an operation needs the class object.
    A saved reference may outlive the initialization of the entire array. -/
def recordAt (m : Memory) (a : Addr) : Except Fault (Addr × Block) := do
  let b ← m.element a
  if b.phase == .reserved || b.phase == .ended then throw (.ub "object outside its lifetime")
  if b.elements.isSome then
    if let some (.record _) := b.ty then
      let .loc child ← m.deref (.ptr a) | throw (.unsupported "missing class element")
      let elem ← m.element child
      if elem.phase == .reserved || elem.phase == .ended then throw (.ub "object outside its lifetime")
      return (child, elem)
  return (a, b)

def member (m : Memory) (obj : Value) (id : String) : Except Fault Value := do
  let .loc a := obj | throw (.unsupported "member access requires an object")
  let (_, b) ← m.recordAt a
  let some f := b.fields.find? (·.id == id) | throw (.unsupported s!"unknown field {id}")
  let some field := f.binding | throw (.ub "use of uninitialized member")
  return .loc field

/-- The array block carries the element type for pointer operations and the
    declared extent for bounds checks. An initializer must match both. -/
def arrayMember (m : Memory) (obj : Value) (field : Param) : Except Fault Addr := do
  let .array t n := field.ty | throw (.unsupported "expected an array field")
  let .loc a ← m.member obj field.id | throw (.unsupported "missing array field")
  let b ← m.storageAt a
  unless !field.isRef && b.ty == some t && b.size == n && a.index == 0 &&
      b.position.isSome && b.storage == .member do
    throw (.unsupported "invalid array field destination")
  return a

def scalarElement : Ty → Bool
  | .void | .record _ | .array .. => false
  | _ => true

/-- [expr.new]/22–25. Reserve before evaluating the first clause. The
    current scope owns rollback until initialization succeeds. A scalar
    array has no destructor actions, even after completing a prefix. -/
def reserveScalarArray (m : Memory) (t : Ty) (n : Nat) : Except Fault (Memory × Addr) := do
  unless scalarElement t do throw (.unsupported "expected scalar array elements")
  let s :: rest := m.scopes | throw (.unsupported "array outside scope")
  let (m', a) ← m.reserve (.dynamic true) n [] .uninit (some t)
    (phase := .constructing) (scalarPrefix := some 0)
  return ({ m' with scopes := { s with owned := a.block :: s.owned } :: rest }, a)

/-- [basic.life], [dcl.init.aggr]. A local array is named before its rows
    are built. A member already has its rows, so mark those rows as well.
    No traversal of individual scalars is required. -/
def beginArray (m : Memory) (a : Addr) : Ty → Except Fault Memory
  | .array t n => do
    if let .record _ := t.arrayShape.1 then return m
    let b ← m.storageAt a
    unless a.index == 0 && b.size == n && b.ty == some t do
      throw (.unsupported "array initialization type mismatch")
    let b := { b with scalarPrefix := some 0, phase := .constructing }
    let m := { m with blocks := m.blocks.setIfInBounds a.block (some b) }
    (b.elements.getD #[]).foldlM (fun mem child => beginArray mem child t) m
  | _ => .error (.unsupported "expected array initialization")

/-- The element initializer may start the next lifetime. Ordinary writes,
    including writes through aliases, must target a completed element. -/
def initItem (m : Memory) (a : Addr) (v : Value) : Except Fault Memory :=
  match m.element a with
  | .error f => .error f
  | .ok b =>
    match b.scalarPrefix with
    | none => m.write (.loc a) v
    | some n =>
      if a.index = n then
        let b := { b with scalarPrefix := some (n+1) }
        let m := { m with blocks := m.blocks.setIfInBounds a.block (some b) }
        m.write (.loc a) v
      else .error (.unsupported "out-of-order array initialization")

/-- Complete the omitted suffix after the explicit prefix. A missing
    initializer leaves the whole array indeterminate. A list supplies
    the element type's zero value. Both representations stay sparse. -/
def fillScalarTail (m : Memory) (a : Addr) (start : Nat) (v : Value) :
    Except Fault Memory := do
  let b ← m.storageAt a
  let progress := decide (b.phase = .constructing ∧ b.scalarPrefix = some start)
  let ready := match b.storage with
    | .auto => progress
    | .member => b.scalarPrefix.getD start == start
    | .dynamic true => progress && b.ty.any scalarElement && b.destructor.isNone
    | _ => false
  unless a.index == 0 && ready && b.elements.isNone && b.fields.isEmpty && start ≤ b.size do
    throw (.unsupported "invalid scalar array suffix")
  let b := { b with cells := b.cells.filter (fun i _ => i < start), fill := v, scalarPrefix := none, phase := .live }
  return { m with blocks := m.blocks.setIfInBounds a.block (some b) }

/-- [expr.new]/23. After the entire suffix is initialized, release the
    lexical rollback obligation. The live allocation remains for delete[]. -/
def releaseScalarArray (m : Memory) (a : Addr) : Except Fault Memory := do
  let b ← m.storageAt a
  unless a.index == 0 && b.storage == .dynamic true && b.phase == .live &&
      b.ty.any scalarElement && b.scalarPrefix.isNone && b.elements.isNone &&
      b.fields.isEmpty && b.destructor.isNone do
    throw (.unsupported "expected a completed dynamic scalar array")
  let s :: rest := m.scopes | throw (.unsupported "array outside scope")
  unless s.owned.contains a.block do throw (.unsupported "no lexical owner for scalar array")
  return { m with scopes := { s with owned := s.owned.filter (· != a.block) } :: rest }

/-- Remove a completed object's lexical cleanup. A synthetic aggregate
    constructor may receive it from the surrounding initializer scope. -/
def detach (a : Addr) : List Scope → Except Fault (String × List Scope)
  | [] => .error (.unsupported "no lexical owner for constructed object")
  | s :: rest => do
    if s.owned.contains a.block then
      let some (fn, _) := s.exits.find? (·.2 == .loc a)
        | throw (.unsupported "construction has not completed")
      let s' := { s with
        owned := s.owned.erase a.block
        exits := s.exits.filter (·.2 != .loc a) }
      return (fn, s' :: rest)
    let (fn, tail) ← detach a rest
    return (fn, s :: tail)

/-- An element is attached only after its constructor has returned. No
    cleanup is queued for elements that have not started or not finished. -/
def recordElement (m : Memory) (arr element : Value) : Except Fault Memory := do
  let .loc a := element | throw (.unsupported "array requires a constructed element")
  let (parent, b, _, xs) ← m.building arr
  let child ← m.element a
  unless b.pending == some a && child.arraySite == some ⟨parent.block, xs.size⟩ &&
      child.storage == .member && child.phase == .live && xs.size < b.size do
    throw (.unsupported "unexpected element in record array")
  let (fn, scopes) ← detach a m.scopes
  let element := { child with destructor := some fn }
  let container := { b with elements := some (xs.push a), pending := none }
  let blocks := m.blocks.setIfInBounds a.block (some element)
  return { scopes, blocks := blocks.setIfInBounds parent.block (some container) }

/-- Follow structural rows only. A member array unwinds with its
    enclosing class, even when that class is itself an array element. -/
private def rowOwner (m : Memory) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, id => do
    let some b ← m.blocks[id]? | none
    if let some site := b.rowSite then m.rowOwner fuel site.block
    else if b.storage == .auto then some id else none

/-- Only an automatic array whose current initializer has extended
    temporaries can have a guard to adjust. Dynamic new-initializers
    give their reference arguments full-expression lifetime. -/
def rollbackTarget (m : Memory) (arr : Value) : Option Nat := do
  let .loc parent := arr | none
  let s :: _ := m.scopes | none
  guard (!s.extended.isEmpty)
  m.rowOwner m.blocks.size parent.block

/-- On failure, a completed element still needs its extended referents
    throughout destruction. Leave ordinary temporaries ahead of the array
    and older objects in place. No scope acquires any new cleanup. -/
def orderRollback (m : Memory) (root : Option Nat) : Memory :=
  match root, m.scopes with
  | some id, s :: rest =>
    let owned := orderGuard (· == id) s.extended.contains s.owned
    let exits := orderGuard (selectedCleanup (· == id))
      (selectedCleanup s.extended.contains) s.exits
    { m with scopes := {s with owned, exits} :: rest }
  | _, _ => m

def attachElement (m : Memory) (arr element : Value) : Except Fault Memory := do
  let out ← m.recordElement arr element
  return out.orderRollback (out.rollbackTarget arr)

/-- [class.temporary]/4, [except.ctor]/2. An aggregate can reserve storage
    before a nested temporary and finish *after* it. Align both cleanup lists
    with completion order, including an array's earlier rollback entry. -/
def schedule (s : Scope) (a : Addr) (name : String) : Scope :=
  { s with
    owned := a.block :: s.owned.erase a.block
    exits := (name, .loc a) :: s.exits.filter (·.2 != .loc a) }

/-- Automatic arrays keep their lexical cleanup and members stay with their
    parent. A completed new[] no longer needs lexical rollback. -/
def finishArray (m : Memory) (arr : Value) : Except Fault (Memory × Value) := do
  let (a, b, dynamic, xs) ← m.building arr
  unless b.pending.isNone && xs.size == b.size do
    throw (.unsupported "incomplete record array")
  let blocks := m.blocks.setIfInBounds a.block (some { b with phase := .live, scalarPrefix := none })
  if dynamic then
    let (_, scopes) ← detach a m.scopes
    return ({ blocks, scopes }, .ptr a)
  if b.storage = .auto then
    let s :: rest := m.scopes | throw (.unsupported "array outside scope")
    return ({ blocks, scopes := schedule s a "" :: rest }, arr)
  return ({ m with blocks }, arr)

def adopt (m : Memory) (obj : Value) (field : Param) (val : Value) :
    Except Fault Memory := do
  let .loc parent := obj | throw (.unsupported "field owner is not an object")
  let .loc child := val | throw (.unsupported "expected a constructed member")
  let owner ← m.element parent
  let member ← m.element child
  let some slot := owner.fields.find? (·.id == field.id)
    | throw (.unsupported "unknown class member")
  let isBase := isBaseSlot field
  if slot.isRef || slot.binding != some child ||
      member.destructor.isSome || member.phase != .live then
    throw (.unsupported "invalid or repeated member initialization")
  let some (root, _) := m.rootPosition m.blocks.size parent.block
    | throw (.unsupported "invalid owner path")
  unless child.index == 0 && child.block != root &&
      member.storage == .member && member.ty == some field.ty &&
      member.position == some (parent.block, slot.offset) do
    throw (.unsupported "invalid class member initializer")
  let expectedRoot := if isBase then some (owner.derivedRoot.getD parent) else none
  if member.derivedRoot != expectedRoot then throw (.unsupported "inconsistent base ownership")
  let (fn, scopes) ← detach child m.scopes
  let nested := { member with destructor := some fn }
  return { scopes, blocks := m.blocks.setIfInBounds child.block (some nested) }

def initField (m : Memory) (obj : Value) (field : Param) (val : Value) : Except Fault Memory := do
  if !field.isRef then
    if let .record _ := field.ty then return ← m.adopt obj field val
    if let .array .. := field.ty then throw (.unsupported "expected element-wise initialization")
    let .loc a ← m.member obj field.id | throw (.unsupported "missing scalar member")
    return ← m.initScalar a val
  let .loc a := obj | throw (.unsupported "field initialization requires an object")
  let .loc ref := val | throw (.unsupported "reference member requires a glvalue")
  let _ ← m.element ref
  let b ← m.element a
  let some f := b.fields.find? (·.id == field.id) | throw (.unsupported "unknown reference member")
  if !f.isRef || f.binding.isSome then throw (.unsupported "invalid reference initialization")
  let fields := b.fields.map (fun slot =>
    if slot.id == field.id then { slot with binding := some ref } else slot)
  return { m with blocks := m.blocks.setIfInBounds a.block (some { b with fields }) }

/-- Implicit memberwise copy or move for scalar and reference members. -/
def copyRecord (m : Memory) (fields : List Param) (dst src : Value) : Except Fault Memory :=
  fields.foldlM (fun mem f => do
    if !f.isRef then
      if let .record _ := f.ty then throw (.unsupported "copy requires a member constructor")
      if let .array .. := f.ty then throw (.unsupported "copy requires element initializers")
    let loc ← mem.member src f.id
    let val ← if f.isRef then pure loc else mem.load loc
    mem.initField dst f val) m

/-- Complete the lifetime transition without changing the owner or identity.
    No scalar value is written by vacuous initialization. -/
def markLive (m : Memory) (a : Addr) : Memory :=
  match m.blocks[a.block]? with
  | some (some b) =>
    if b.phase == .reserved || b.phase == .constructing then
      { m with blocks := m.blocks.setIfInBounds a.block (some { b with phase := .live, scalarPrefix := none }) }
    else m
  | _ => m

/-- [dcl.init] Vacuous initialization preserves preliminary zeroes or
    indeterminate contents, including in the leaves of a matrix. -/
def defaultMember (m : Memory) (a : Addr) : Ty → Except Fault Memory
  | .array t _ => do
    let b ← m.storageAt a
    let m ← (b.elements.getD #[]).foldlM (fun mem child => defaultMember mem child t) m
    return m.markLive a
  | .record _ | .void => .error (.unsupported "invalid default scalar member")
  | _ => .ok (m.markLive a)

/-- Embedded row arrays complete here. An outer allocation has a separate
    finishArray step, including its potential transfer to dynamic storage. -/
def finishRows (m : Memory) (a : Addr) : Memory :=
  match m.blocks[a.block]? with
  | some (some {storage := .member, ..}) => m.markLive a
  | _ => m

/-- Registration marks successful completion. A failed constructor
    unwinds its children without ever reaching this transition. -/
def onExit (m : Memory) (name : String) (obj : Value) : Memory :=
  match obj, m.scopes with
  | .loc a, s :: rest => { m.markLive a with scopes := schedule s a name :: rest }
  | _, _ => m

/-- [stmt.jump]/2. Retire intervening scalars and arrays before invoking an
    older destructor. After the last destructor, leave can retire the rest. -/
def interleaveExits : List Nat → List (String × Value) → List (String × Value)
  | _, [] => []
  | [], pending => pending
  | id :: ids, (fn, obj) :: pending =>
    let loc := Value.loc ⟨id, 0⟩
    if obj == loc then (fn, obj) :: interleaveExits ids pending
    else ("", loc) :: interleaveExits ids ((fn, obj) :: pending)

def actions (m : Memory) : List (String × Value) :=
  match m.scopes with
  | [] => []
  | s :: _ =>
    -- A constructor that did not finish can already have retired its subobjects.
    let active := fun id : Nat => m.blocks[id]?.join.any fun b =>
      b.phase != .ended || b.owedAt.isSome
    let exits := s.exits.filter fun (_, v) =>
      match v with
      | .loc a => active a.block
      | _ => false
    interleaveExits (s.owned.filter active) exits

private theorem exits_sublist (ids : List Nat) (pending : List (String × Value)) :
    pending.Sublist (interleaveExits ids pending) := by
  induction ids generalizing pending with
  | nil => cases pending <;> exact List.Sublist.refl _
  | cons id ids ih =>
    cases pending with
    | nil => exact .slnil
    | cons e es =>
      obtain ⟨fn, obj⟩ := e
      simp only [interleaveExits]
      split
      · exact .cons_cons _ (ih es)
      · exact .cons _ (ih _)

/-- [basic.life]/9. A missing nontrivial object must still reach its
    implicit destructor check. Its registration remains between the same
    surviving exits, including when scalar retirements are interleaved. -/
theorem active_exits {m : Memory} {s : Scope} {ss : List Scope}
    (scopes : m.scopes = s :: ss) :
    (s.exits.filter fun (_, v) => match v with
      | .loc a => m.blocks[a.block]?.join.any fun b => b.phase != .ended || b.owedAt.isSome
      | _ => false).Sublist m.actions := by
  rw [actions, scopes]
  exact exits_sublist _ _

theorem owed_actions {m : Memory} {s : Scope} {ss : List Scope} {a : Addr} {d : String}
    (scopes : m.scopes = s :: ss) (pending : (d, Value.loc a) ∈ s.exits)
    (present : m.blocks[a.block]? = some (some b)) (due : b.owedAt = some atLoc) :
    (d, Value.loc a) ∈ m.actions := by
  apply (active_exits scopes).subset
  exact List.mem_filter.mpr ⟨pending, by simp [present, due]⟩

/-- Only completed, owned subobjects contribute cleanup actions. The owner
    body runs before these actions. Nested field bodies get their own list. -/
def fieldActions (m : Memory) (fields : List Member) : List (String × Value) :=
  fields.reverse.filterMap fun f => do
    guard (!f.isRef)
    let a ← f.binding
    let some b ← m.blocks[a.block]? | none
    guard (b.destructor.isSome || (b.phase != .reserved && b.phase != .ended))
    return (b.destructor.getD "", .loc a)

def elementActions (m : Memory) (xs : Array Addr) : List (String × Value) :=
  xs.toList.reverse.filterMap fun elem => do
    let some child ← m.blocks[elem.block]? | none
    return (child.destructor.getD "", .loc elem)

def memberActions (m : Memory) (obj : Value) : List (String × Value) :=
  match obj with
  | .loc a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      match b.elements with
      | none => m.fieldActions b.fields
      | some xs => m.elementActions xs
    | _ => []
  | _ => []

/-- Release a complete object's storage, including the former storage of
    its recursively owned subobjects. References are never owners. -/
def endRecord (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a => m.expire a.block
  | _ => m

/-- [basic.life]/6–7, [basic.stc.inherit]/1. A finished subobject
    retains its storage, location and bounds during sibling teardown.
    Revoke the entire initialized prefix and the destructor obligation.
    A complete object releases its storage at the end of cleanup. -/
def finishDestruction (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      if b.storage = .member then
        let ended := {b with phase := .ended, scalarPrefix := none, destructor := none}
        {m with blocks := m.blocks.setIfInBounds a.block (some ended)}
      else m.endRecord obj
    | _ => m.endRecord obj
  | _ => m.endRecord obj

def array (m : Memory) (id : String) (size : Nat) (vs : List Value)
    (fill : Value := .num 0) (ty : Option Ty := none) : Except Fault Memory := do
  let (m', a) ← m.reserve .auto size vs fill ty
  m'.name id a true

def alloc (m : Memory) (isArray : Bool) (size : Nat) (vs : List Value)
    (fill : Value := .num 0) (ty : Option Ty := none) : Except Fault (Memory × Value) := do
  if !isArray && size != 1 then throw (.unsupported "invalid scalar allocation size")
  let (m', a) ← m.reserve (.dynamic isArray) size vs fill ty
  return (m', .ptr a)

/-- A class prvalue may supply the result object of a scalar new-expression
    or a throw-expression. Transfer the completed object, including its
    destruction obligation. Neither operation copies a record. -/
structure ResultSlot where
  addr : Addr
  block : Block
  scope : Scope
  rest : List Scope
  dtor : String

def exitsAt (a : Addr) : String × Value → Bool
  | (_, .loc b) => a == b
  | _ => false

structure Completed (m : Memory) (obj : Value) (t : ResultSlot) : Prop where
  location : obj = .loc t.addr
  scope : m.scopes = t.scope :: t.rest
  block : m.blocks[t.addr.block]? = some (some t.block)
  nonnull : t.addr.block ≠ 0
  start : t.addr.index = 0
  single : t.block.size = 1
  whole : t.block.position = none
  automatic : t.block.storage = .auto
  live : t.block.phase = .live
  owned : t.addr.block ∈ t.scope.owned
  cleanup : (t.scope.exits.find? (exitsAt t.addr)).map Prod.fst = some t.dtor

def completed? (m : Memory) (obj : Value) : Option ResultSlot := do
  let .loc a := obj | none
  let s :: rest := m.scopes | none
  let some b ← m.blocks[a.block]? | none
  if a.block ≠ 0 ∧ a.index = 0 ∧ b.size = 1 ∧ b.position = none ∧ b.storage = .auto ∧
      b.phase = .live ∧ a.block ∈ s.owned then
    let d ← (s.exits.find? (exitsAt a)).map Prod.fst
    some ⟨a, b, s, rest, d⟩
  else none

theorem completed_iff : m.completed? obj = some t ↔ Completed m obj t := by
  constructor
  · intro h
    cases obj <;> try contradiction
    rename_i a
    cases hs : m.scopes with
    | nil => simp [completed?, hs] at h
    | cons scope rest =>
      rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [completed?, hs, hb] at h
      obtain ⟨⟨nz, first, single, root, auto, live, owned⟩, h⟩ := h
      cases hd : scope.exits.find? (exitsAt a) <;> simp [hd] at h
      cases h
      exact ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, by simp [hd]⟩
  · cases t
    rintro ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, hd⟩
    simp only at hs hb nz first single root auto live owned hd
    simp [completed?, hs, hb, nz, first, single, root, auto, live, owned, hd]

def ResultSlot.detach (t : ResultSlot) : Scope :=
  { t.scope with
    owned := t.scope.owned.filter (· != t.addr.block)
    exits := t.scope.exits.filter (!exitsAt t.addr ·) }

def transfer (m : Memory) (t : ResultSlot) (dest : Storage) : Memory :=
  { blocks := m.blocks.setIfInBounds t.addr.block
      (some { t.block with storage := dest, destructor := some t.dtor })
    scopes := t.detach :: t.rest }

/-- Transfer changes just the storage authority and schedules exactly
    the same destructor under its new owner. An empty name still calls
    for subobject cleanup. -/
theorem transfer_spec (h : Completed m obj t) (dest : Storage) :
    let out := m.transfer t dest
    out.blocks[t.addr.block]? =
      some (some {t.block with storage := dest, destructor := some t.dtor}) ∧
    out.blocks.size = m.blocks.size ∧ out.scopes = t.detach :: t.rest ∧
    t.addr.block ∉ t.detach.owned ∧
    (∀ e ∈ t.detach.exits, exitsAt t.addr e = false) ∧
    ∀ j, j ≠ t.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have bound := (Array.getElem?_eq_some_iff.mp h.block).choose
  refine ⟨by simp [transfer, bound], by simp [transfer], rfl,
    by simp [ResultSlot.detach], ?_, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩
  intro e he
  simpa [ResultSlot.detach] using (List.mem_filter.mp he).2

def toHeap (m : Memory) (obj : Value) : Except Fault (Memory × Value) := do
  let some t := m.completed? obj | throw (.unsupported "new requires a completed object")
  return (m.transfer t (.dynamic false), .ptr t.addr)

private def deleteTarget (m : Memory) (isArray : Bool) (p : Value) :
    Except Fault (Option (Addr × Block)) := do
  let .ptr a := p | throw (.unsupported "delete requires a pointer")
  if a == .null then return none
  let b ← m.storageAt a
  if a.index != 0 then throw (.ub "delete of interior pointer")
  if b.phase == .destroying then throw (.ub "destructor already running")
  if b.phase != .live || b.storage != .dynamic isArray then throw (.ub "mismatched or invalid delete")
  return some (a, b)

/-- Check single-object delete before invoking user code, while the members
    are still accessible. endRecord retires the storage after the destructor. -/
def deleting (m : Memory) (ptr : Value) : Except Fault (Option (String × Value)) := do
  let some (a, b) ← m.deleteTarget false ptr | return none
  return b.destructor.map (fun name => (name, .loc a))

/-- For record arrays the control machine schedules the reverse prefix
    before retiring the allocation. Scalar arrays and null need no dispatch. -/
def deletingArray (m : Memory) (ptr : Value) : Except Fault (Option Value) := do
  let some (a, b) ← m.deleteTarget true ptr | return none
  return if b.elements.isSome then some (.loc a) else none

/-- [class.dtor], [class.cdtor]. Entering a destructor prevents a second
    delete, while permitting member access until the body finishes. -/
def beginDestruction (m : Memory) (obj : Value) : Except Fault Memory := do
  let .loc a := obj | throw (.unsupported "expected object for destruction")
  let b ← m.storageAt a
  if a.index != 0 then throw (.ub "destruction of interior pointer")
  if b.phase == .destroying then throw (.ub "destructor already running")
  unless b.phase == .live do throw (.ub "destruction outside its lifetime")
  let b' := { b with phase := .destroying }
  return { m with blocks := m.blocks.setIfInBounds a.block (some b') }

/-- A compiler-generated destructor still ends the class lifetime before
    member destruction. A scalar or an array cleanup has no such call. -/
def implicitDestruction (m : Memory) (obj : Value) : Except Fault Memory := do
  let .loc a := obj | throw (.unsupported "expected implicit destruction target")
  let b ← m.storageAt a
  if b.phase == .ended then throw (.ub "destruction outside its lifetime")
  if let some (.record _) := b.ty then
    if b.elements.isNone && b.phase == .live then return ← m.beginDestruction obj
  return m

def free (m : Memory) (isArray : Bool) (p : Value) : Except Fault Memory := do
  let some (a, b) ← m.deleteTarget isArray p | return m
  if b.destructor.isSome then throw (.unsupported "record requires destructor dispatch")
  return m.expire a.block

def address (m : Memory) (loc : Value) : Except Fault Value := do
  let .loc a := loc | throw (.unsupported "address requires a glvalue")
  let b ← m.element a
  return .ptr (b.arraySite.getD a)

/-- [expr.add] A pointer to an array object advances in whole arrays.
    For a row, reuse its enclosing array. For an outermost array create a
    single cached view whose one entry denotes the entire original array. -/
def arrayAddress (m : Memory) (loc : Value) (elem : Ty) (n : Nat) :
    Except Fault (Memory × Value) := do
  let .loc a := loc | throw (.unsupported "array address requires a glvalue")
  let b ← m.element a
  unless a.index == 0 && b.ty == some elem && b.size == n do
    throw (.unsupported "array address type mismatch")
  if let some parent := b.rowSite then return (m, .ptr parent)
  if let some view := b.whole then return (m, .ptr view)
  let (m, view) ← m.reserve .member 1 [] .uninit (some (.array elem n)) (some (a.block, 0))
  let wrapper ← m.storageAt view
  let width := if b.recordBytes > 0 then b.recordBytes else scalarBytes elem
  let wrapper := { wrapper with elements := some #[a], recordBytes := n * width }
  let blocks := m.blocks.setIfInBounds view.block (some wrapper)
  let blocks := blocks.setIfInBounds a.block (some { b with whole := some view })
  return ({ m with blocks }, .ptr view)

def rowAt (m : Memory) (parent : Addr) (index : Nat) : Except Fault (Addr × Ty × Nat) := do
  let site := {parent with index}
  let .loc a ← m.deref (.ptr site) | throw (.unsupported "missing array row")
  let b ← m.storageAt a
  let some t := b.ty | throw (.unsupported "missing row element type")
  unless b.rowSite == some site do throw (.unsupported "inconsistent array row")
  return (a, t, b.size)

def receiver (m : Memory) (v : Value) : Except Fault (Addr × Block) := do
  let loc ← match v with
    | .ptr _ => m.deref v
    | _ => pure v
  let .loc a := loc | throw (.unsupported "expected a class object")
  m.recordAt a

/-- [class.base.init]/16. A call on the object from a base initializer
    cannot bypass the construction of its required base subobjects. -/
def checkCall (m : Memory) (v : Value) : Except Fault Unit := do
  let (_, b) ← m.receiver v
  if b.phase == .constructing && b.fields.any (fun f =>
      (f.id.startsWith "base:" || f.id.startsWith "virtual:") &&
      (f.binding.bind fun a => m.phaseAt a.block) != some .live) then
    throw (.ub "member call before base initialization")

def isBaseSubobject (m : Memory) (v : Value) : Except Fault Bool := do
  let (_, b) ← m.receiver v
  return b.derivedRoot.isSome

def mostDerived (m : Memory) (v : Value) : Except Fault Value := do
  let (a, b) ← m.receiver v
  let root := b.derivedRoot.getD a
  let _ ← m.element root
  return .loc root

def recordName (m : Memory) (v : Value) : Except Fault String := do
  let (_, b) ← m.receiver v
  let some (.record name) := b.ty | throw (.unsupported "expected a record type")
  return name

/-- [class.mi]. Each non-virtual edge selects a subobject in its own parent.
    A virtual edge selects the one slot owned by the most-derived object. -/
private def baseStep (m : Memory) (loc : Value) (edge : String × Bool) : Except Fault Value := do
  let (name, shared) := edge
  let owner ← if shared then m.mostDerived loc else pure loc
  let id := (if shared then "virtual:" else "base:") ++ name
  let .loc a ← m.member owner id | throw (.unsupported "missing base subobject")
  -- [class.cdtor]/3 requires the source to have started. The target
  -- merely needs storage unless it is itself the next edge's source.
  let _ ← m.element a
  return .loc a

def baseCast (m : Memory) (path : List (String × Bool)) (v : Value) : Except Fault Value :=
  match v with
  | .ptr ⟨0, 0⟩ => .ok v
  | .ptr _ => do m.address (← path.foldlM m.baseStep (← m.deref v))
  | .loc _ => path.foldlM m.baseStep v
  | _ => .error (.unsupported "expected a class pointer or glvalue")

theorem baseCast_null (m : Memory) (path : List (String × Bool)) :
    m.baseCast path (.ptr .null) = .ok (.ptr .null) := by rfl

/-- A shared edge forgets how we reached the most-derived object, including
    when later projections select non-virtual bases inside the shared base. -/
theorem baseCast_shared (m : Memory) (x y : Addr) (name : String) (tail : List (String × Bool))
    (sameRoot : m.mostDerived (.loc x) = m.mostDerived (.loc y)) :
    m.baseCast ((name, true) :: tail) (.loc x) = m.baseCast ((name, true) :: tail) (.loc y) := by
  simp [baseCast, List.foldlM_cons, baseStep, sameRoot]

/-- [expr.add] permits forming a one-past pointer, including for a scalar of extent one. -/
def offset (m : Memory) (p : Value) (delta : Int) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "offset requires a pointer")
  if a == .null && delta == 0 then return p
  let b ← m.storageAt a
  let i := (a.index : Int) + delta
  if i < 0 || i > (b.size : Int) then throw (.ub "pointer arithmetic outside array")
  return .ptr { a with index := i.toNat }

def diff (m : Memory) (p q : Value) : Except Fault Int := do
  let .ptr a := p | throw (.unsupported "difference requires pointers")
  let .ptr b := q | throw (.unsupported "difference requires pointers")
  if a == .null && b == .null then return 0
  let _ ← m.storageAt a
  if a.block != b.block then throw (.ub "pointer subtraction across objects")
  return (a.index : Int) - (b.index : Int)

/-- [expr.eq]/3.1. A complete allocation supplies its arithmetic extent.
    A pointer to the whole array has extent one and the *same* complete
    owner. An ordinary row or member cannot stand in for this view. -/
inductive CompleteExtent (m : Memory) (id : Nat) : Nat → Nat → Prop where
  | direct {b : Block} : m.blocks[id]? = some (some b) → b.position = none →
      0 < b.size → CompleteExtent m id id b.size
  | whole {view array : Block} : m.blocks[id]? = some (some view) →
      view.position = some (root, 0) → view.size = 1 →
      m.blocks[root]? = some (some array) → array.whole = some ⟨id, 0⟩ →
      array.position = none → 0 < array.size → CompleteExtent m id root 1

/-- Matching the back-link prevents a first data member at offset zero
    from being mistaken for the result of taking the array's address. -/
def completeExtent (m : Memory) (id : Nat) : Option (Nat × Nat) := do
  let some b ← m.blocks[id]? | none
  match b.position with
  | none => if 0 < b.size then some (id, b.size) else none
  | some (root, offset) =>
    let some owner ← m.blocks[root]? | none
    if offset = 0 ∧ b.size = 1 ∧ owner.whole = some ⟨id, 0⟩ ∧
        owner.position = none ∧ 0 < owner.size then some (root, 1)
    else none

theorem completeExtent_iff {m : Memory} {id root n : Nat} :
    m.completeExtent id = some (root, n) ↔ CompleteExtent m id root n := by
  constructor
  · intro h
    rcases hb : m.blocks[id]? with _ | (_ | b) <;> simp [completeExtent, hb] at h
    cases hp : b.position with
    | none =>
      simp [hp] at h
      obtain ⟨pos, rfl, rfl⟩ := h
      exact .direct hb hp pos
    | some pos =>
      obtain ⟨parent, offset⟩ := pos
      rcases ho : m.blocks[parent]? with _ | (_ | owner) <;> simp [hp, ho] at h
      obtain ⟨⟨rfl, size, back, top, pos⟩, rfl, rfl⟩ := h
      exact .whole hb hp size ho back top pos
  · intro h
    cases h with
    | direct hb hp pos => simp [completeExtent, hb, hp, pos]
    | whole hv hp size ho back top pos => simp [completeExtent, hv, hp, size, ho, back, top, pos]

/-- The first successful address-of on a complete array installs an
    extent-one view and leaves the original element extent intact. -/
theorem arrayAddress_extent {m out : Memory} {a view : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (top : b.position = none)
    (row : b.rowSite = none) (fresh : b.whole = none)
    (h : m.arrayAddress (.loc a) elem n = .ok (out, .ptr view)) :
    view = ⟨m.blocks.size, 0⟩ ∧ CompleteExtent out view.block a.block 1 ∧
    CompleteExtent out a.block a.block b.size := by
  obtain ⟨ha, get⟩ := Array.getElem?_eq_some_iff.mp hb
  have nz : m.blocks.size ≠ 0 := by omega
  by_cases zero : a.block = 0
  · simp [arrayAddress, element, storageAt, zero, Bind.bind, Except.bind] at h
  by_cases within : a.index < b.size
  · by_cases bad : (a.index == 0 && b.ty == some elem && b.size == n) = false
    · simp [arrayAddress, element, storageAt, zero, hb, within, bad, Bind.bind, Except.bind] at h
    have good : (a.index == 0 && b.ty == some elem && b.size == n) = true := by simpa [and_assoc] using bad
    by_cases full : 2^31 ≤ m.blocks.size
    · simp [arrayAddress, element, storageAt, zero, hb, within, good, row, fresh,
        reserve, Bind.bind, Except.bind, full] at h
    simp [arrayAddress, element, storageAt, zero, hb, within, good, row, fresh,
      reserve, Bind.bind, Except.bind, pure, Except.pure, full, nz] at h
    obtain ⟨rfl, rfl⟩ := h
    have pos : 0 < b.size := by omega
    simp [← completeExtent_iff, completeExtent, Nat.lt_succ_of_lt ha, top, pos, Nat.ne_of_lt ha]
  · simp [arrayAddress, element, storageAt, zero, hb, within, Bind.bind, Except.bind] at h

/-- Both orientations of the complete start versus unrelated end case
    are permitted. The relation uses only the two storage witnesses. -/
inductive UnspecifiedEquality (m : Memory) (a b : Addr) : Prop where
  | startEnd : CompleteExtent m a.block x n → CompleteExtent m b.block y k →
      x ≠ y → a.index = 0 → b.index = k → UnspecifiedEquality m a b
  | endStart : CompleteExtent m a.block x n → CompleteExtent m b.block y k →
      x ≠ y → a.index = n → b.index = 0 → UnspecifiedEquality m a b

def unspecifiedEq (m : Memory) (a b : Addr) : Bool :=
  match m.completeExtent a.block, m.completeExtent b.block with
  | some (x, n), some (y, k) =>
    x != y && ((a.index == 0 && b.index == k) || (b.index == 0 && a.index == n))
  | _, _ => false

theorem unspecifiedEq_iff {m : Memory} {a b : Addr} :
    m.unspecifiedEq a b = true ↔ UnspecifiedEquality m a b := by
  constructor
  · intro h
    unfold unspecifiedEq at h
    split at h
    · rename_i x n y k ha hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨ne, ⟨l, r⟩ | ⟨r, l⟩⟩
      · exact .startEnd (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
      · exact .endStart (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
    · contradiction
  · intro h
    cases h with
    | startEnd ha hb ne l r | endStart ha hb ne l r =>
      simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb, ne, l, r]

theorem unspecifiedEq_symm (m : Memory) (a b : Addr) :
    m.unspecifiedEq a b = m.unspecifiedEq b a := by
  unfold unspecifiedEq
  rcases m.completeExtent a.block with _ | ⟨x, n⟩ <;>
    rcases m.completeExtent b.block with _ | ⟨y, k⟩ <;> simp [bne_comm, Bool.or_comm]

/-- No two views of the same allocation introduce an extra alternative. -/
theorem same_owner_fixed {m : Memory} {a b : Addr}
    (ha : CompleteExtent m a.block owner n) (hb : CompleteExtent m b.block owner k) :
    m.unspecifiedEq a b = false := by
  simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb]

private def token (a : Addr) : Nat := 2^32 * a.block + a.index

private def decode (n : Nat) : Addr := ⟨n / 2^32, n % 2^32⟩

private def representable (m : Memory) (a : Addr) : Bool :=
  a.index < 2^32 && (a == .null || (a.block != 0 && a.block < 2^31 &&
    match m.blocks[a.block]? with
    | some (some b) => a.index <= b.size
    | _ => false))

def toInteger (m : Memory) (p : Value) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "pointer to integer requires a pointer")
  if !m.representable a then throw (.unsupported "invalid pointer to integer")
  return .num (token a)

/-- Reject integer casts that would silently reinterpret storage through an
    unrelated pointee type. Null has no pointee to check. -/
def canView (m : Memory) (a : Addr) (target : Option Ty) : Bool :=
  match target with
  | none => true
  | some _ =>
    a == .null || match m.blocks[a.block]? with
      | some (some b) => b.ty == target
      | _ => false

def toPointer (m : Memory) (v : Value) (target : Option Ty := none) : Except Fault Value := do
  let .num n := v | throw (.unsupported "integer to pointer requires an integer")
  let a := decode n.toNat
  if n < 0 || !m.representable a then throw (.unsupported "unrecognized pointer token")
  if !m.canView a target then throw (.unsupported "pointer token has a different pointee type")
  return .ptr a

private theorem decode_token (a : Addr) (h : a.index < 2^32) : decode (token a) = a := by
  simp [decode, token, Nat.mul_add_div (by decide : 2^32 > 0),
    Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

/-- [expr.reinterpret.cast] with matching target pointee type. -/
theorem pointer_roundtrip_as {m : Memory} {a : Addr} {target : Option Ty} {v : Value}
    (view : m.canView a target = true) (h : m.toInteger (.ptr a) = .ok v) :
    m.toPointer v target = .ok (.ptr a) := by
  by_cases hr : m.representable a = true
  · simp [toInteger, hr] at h
    cases h
    have hi : a.index < 2^32 := by
      simp [representable] at hr
      exact hr.1
    simp [toPointer, decode_token a hi, hr, view]
    rfl
  · simp [toInteger, hr] at h
    cases h

theorem pointer_roundtrip {m : Memory} {p v : Value}
    (h : m.toInteger p = .ok v) : m.toPointer v = .ok p := by
  cases p <;> try contradiction
  exact pointer_roundtrip_as rfl h

/-- A write through any alias is visible at the shared location. -/
theorem load_write {m m' : Memory} {loc val : Value}
    (h : m.write loc val = .ok m') (init : val ≠ .uninit) : m'.load loc = .ok val := by
  cases loc <;> simp [write] at h
  case loc a =>
    cases he : m.element a with
    | error _ => simp [he] at h
    | ok b =>
      simp [he] at h
      cases ready : accessFault b a.index <;> simp [ready] at h
      have ready' : accessFault {b with cells := b.cells.insert a.index val} a.index = none := ready
      subst m'
      unfold element storageAt at he
      split at he
      · contradiction
      · rename_i hn
        split at he
        · rename_i b' hb
          simp at he
          subst b'
          split at hn
          · contradiction
          · rename_i hnz
            split at hn
            · rename_i b' hb'
              cases hn
              have hsize := (Array.getElem?_eq_some_iff.mp hb').choose
              simp [load, element, storageAt, hnz, hsize, hb, ready',
                Std.TreeMap.getD_insert_self]
            · contradiction
        · contradiction

/-- An element outside the initialized prefix cannot be read or assigned
    through any glvalue naming its cell, even when it has pre-zeroed storage. -/
theorem scalar_before_lifetime {m : Memory} {a : Addr} {b : Block} {n : Nat}
    (nonnull : a.block ≠ 0) (liveBlock : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some n) (future : n ≤ a.index)
    (v : Value) :
    m.load (.loc a) = .error (.ub "array element outside its lifetime") ∧
    m.write (.loc a) v = .error (.ub "array element outside its lifetime") := by
  simp [load, write, element, storageAt, nonnull, liveBlock, within, accessFault, cellPhase, progress, Nat.not_lt.mpr future]

/-- Each completed scalar initializer is visible to the following clause. -/
theorem load_initItem {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initItem a v = .ok m') (init : v ≠ .uninit) : m'.load (.loc a) = .ok v := by
  cases he : m.element a with
  | error e => simp [initItem, he] at h
  | ok b =>
    cases hp : b.scalarPrefix with
    | none =>
      simp [initItem, he, hp] at h
      exact load_write h init
    | some n =>
      by_cases hn : a.index = n
      · simp [initItem, he, hp, hn] at h
        exact load_write h init
      · simp [initItem, he, hp, hn] at h

section ScalarPrefix

variable {m : Memory} {a : Addr} {b : Block} {k : Nat} {v : Value}

/-- [dcl.init.aggr], [basic.life]/1. For an in-bounds scalar array slot
    with a tracked prefix, only the next initializer can start a lifetime.
    It changes just one cell and the length of the completed prefix. -/
theorem initItem_prefix (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some k) (v : Value) :
    m.initItem a v =
      if a.index = k then
        .ok {m with
          blocks := m.blocks.setIfInBounds a.block
            (some {b with scalarPrefix := some (k+1), cells := b.cells.insert k v})}
      else .error (.unsupported "out-of-order array initialization") := by
  unfold initItem
  simp [element, storageAt, nz, present, within, progress]
  split
  · rename_i eq
    have bound := (Array.getElem?_eq_some_iff.mp present).choose
    rw [eq] at within
    rw [write]
    simp [element, storageAt, nz, bound, within, accessFault, cellPhase, eq,
      Array.setIfInBounds_setIfInBounds]
  · rfl

theorem initItem_prefix_iff (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some k) (v : Value) :
    (∃ out, m.initItem a v = .ok out) ↔ a.index = k := by
  rw [initItem_prefix nz present within progress]
  split <;> simp_all

theorem load_prefix {i : Nat} (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some b)) (progress : b.scalarPrefix = some k)
    (within : i < b.size) (earlier : i < k) :
    m.load (.loc ⟨a.block, i⟩) = (match b.cells.getD i b.fill with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x) := by
  rw [load]
  simp [element, storageAt, nz, present, within, accessFault, cellPhase, progress, earlier]

end ScalarPrefix

/-- Binding a reference does not allocate storage or change object identity. -/
theorem reference_alias {m m' : Memory} {id : String} {v : Value} {ty : Option Ty}
    (h : m.bind id true v ty = .ok m') :
    m'.lookup id = .ok v ∧ m'.blocks = m.blocks := by
  cases v <;> simp [bind] at h
  case loc a =>
    cases he : m.element a with
    | error _ =>
      simp [he] at h
      cases h
    | ok b =>
      simp [he] at h
      cases hs : m.scopes with
      | nil =>
        simp [name, hs] at h
        cases h
      | cons s ss =>
        simp [name, hs] at h
        cases h
        simp [lookup, List.lookup_cons_self]
        rfl

/-- Extending a declaration list prepends exactly the new cleanup actions. -/
theorem fieldActions_append (m : Memory) (first last : List Member) :
    m.fieldActions (first ++ last) = m.fieldActions last ++ m.fieldActions first := by
  simp [fieldActions, List.filterMap_append]

/-- A borrowed field never produces a destructor call for the referent. -/
theorem fieldActions_reference (m : Memory) (f : Member) (h : f.isRef = true) :
    m.fieldActions [f] = [] := by
  simp [fieldActions, h, guard]

/-- The last fully constructed element is the first one to be destroyed,
    even if there is also a pending element. -/
theorem memberActions_last {m : Memory} {arr elem : Addr} {owner child : Block}
    {xs : Array Addr} (h₁ : m.blocks[arr.block]? = some (some owner))
    (h₂ : owner.elements = some (xs.push elem))
    (h₃ : m.blocks[elem.block]? = some (some child)) :
    m.memberActions (.loc arr) =
      (child.destructor.getD "", .loc elem) :: m.elementActions xs := by
  simp [memberActions, h₁, h₂, elementActions, h₃]

/-- Attaching an element changes only its entry and the parent. The
    parent remains under construction with precisely one more completed
    element, even when a lifetime extension changes the rollback order. -/
theorem attachElement_commit {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (buildingPhase : b.phase = .constructing) (prefixItems : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (done : m.attachElement (.loc parent) (.loc a) = .ok out) :
    child.phase = .live ∧ parent.block ≠ a.block ∧ xs.size < b.size ∧
    out.blocks[parent.block]? = some (some {b with elements := some (xs.push a), pending := none}) ∧
    (∀ j, j ≠ a.block → j ≠ parent.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∃ fn, out.blocks[a.block]? = some (some {child with destructor := some fn}) ∧
      out.memberActions (.loc parent) = (fn, .loc a) :: out.elementActions xs := by
  by_cases null : parent.block = 0
  · simp [attachElement, recordElement, building, storageAt, null, Bind.bind, Except.bind] at done
  have start : m.building (.loc parent) = .ok (parent, b, b.storage == .dynamic true, xs) := by
    simp [building, storageAt, null, owner, prefixItems, buildingPhase, Bind.bind, Except.bind]
    rfl
  cases hrec : m.recordElement (.loc parent) (.loc a) with
  | error => simp [attachElement, hrec] at done; contradiction
  | ok mid =>
    have same : out.blocks = mid.blocks := by
      simp [attachElement, hrec, Bind.bind, Except.bind] at done
      cases done
      unfold orderRollback
      split <;> rfl
    simp only [recordElement, start, Bind.bind, Except.bind] at hrec
    have get : m.element a = .ok child := by
      cases h : m.element a with
      | error => rw [h] at hrec; contradiction
      | ok c =>
        by_cases hn : a.block = 0
        · simp [element, storageAt, hn] at h
        simp [element, storageAt, hn, present] at h
        split at h <;> cases h
        rfl
    simp [get] at hrec
    rcases hd : detach a m.scopes with f | ⟨fn, scopes⟩ <;> simp [hd] at hrec
    all_goals split at hrec <;> try contradiction
    rename_i valid
    have live : child.phase = .live := by
      have h := valid.1.2
      cases he : child.phase <;> simp [he] at h ⊢ <;> contradiction
    have distinct : parent.block ≠ a.block := by
      intro eq
      rw [eq, present] at owner
      cases owner
      rw [buildingPhase] at live
      contradiction
    have pb := (Array.getElem?_eq_some_iff.mp owner).choose
    have ab := (Array.getElem?_eq_some_iff.mp present).choose
    cases hrec
    have parentAfter : out.blocks[parent.block]? =
        some (some {b with elements := some (xs.push a), pending := none}) := by
      simp [same, pb]
    have childAfter : out.blocks[a.block]? =
        some (some {child with destructor := some fn}) := by
      rw [same, Array.getElem?_setIfInBounds_ne distinct]
      simp [ab]
    refine ⟨live, distinct, valid.2, parentAfter, ?_, fn, childAfter, ?_⟩
    · intro j other outside
      rw [same, Array.getElem?_setIfInBounds_ne (Ne.symm outside),
        Array.getElem?_setIfInBounds_ne (Ne.symm other)]
    · exact memberActions_last parentAfter rfl childAfter

private theorem elementActions_agree {m out : Memory} {xs : Array Addr}
    (same : ∀ x ∈ xs.toList, out.blocks[x.block]? = m.blocks[x.block]?) :
    out.elementActions xs = m.elementActions xs := by
  have keep (x : Addr) (hx : x ∈ xs.toList.reverse) :=
    same x (List.mem_reverse.mp hx)
  unfold elementActions
  generalize xs.toList.reverse = items at keep ⊢
  induction items with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, keep a List.mem_cons_self,
      ih (fun x hx => keep x (List.mem_cons_of_mem _ hx))]

/-- [except.ctor]/3. With distinct storage for the prior elements,
    attachment adds exactly one cleanup ahead of the old ones. -/
theorem attachElement_cleanup {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (buildingPhase : b.phase = .constructing) (prefixItems : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (apart : ∀ x ∈ xs.toList, x.block ≠ a.block ∧ x.block ≠ parent.block)
    (done : m.attachElement (.loc parent) (.loc a) = .ok out) :
    ∃ fn, out.memberActions (.loc parent) = (fn, .loc a) :: m.memberActions (.loc parent) := by
  obtain ⟨_, _, _, _, stable, fn, _, first⟩ :=
    attachElement_commit owner buildingPhase prefixItems present done
  have same : out.elementActions xs = m.elementActions xs :=
    elementActions_agree fun x hx => stable _ (apart x hx).1 (apart x hx).2
  exact ⟨fn, by rw [first, same]; simp [memberActions, owner, prefixItems]⟩

/-- Even if construction stops inside a member array, its cleanup is
    situated between the later and earlier fields. The array's own cleanup
    sees exactly the completed prefix, independently of any pending child. -/
theorem memberArray_cleanup {m : Memory} {parent arr : Addr} {owner b : Block}
    {before after : List Member} {name : String} {off : Nat} {xs : Array Addr}
    (ho : m.blocks[parent.block]? = some (some owner))
    (hr : owner.elements = none)
    (hf : owner.fields = before ++ ⟨name, false, some arr, off⟩ :: after)
    (ha : m.blocks[arr.block]? = some (some b))
    (hp : b.elements = some xs) (hd : b.destructor = some "") :
    m.memberActions (.loc parent) =
      m.fieldActions after ++ ("", .loc arr) :: m.fieldActions before ∧
    m.memberActions (.loc arr) = m.elementActions xs := by
  simp [memberActions, ho, hr, hf, ha, hp, hd, fieldActions, List.filterMap_append, guard]

/-- During unwinding, later rows are visited before the interrupted row.
    Only completed elements of that row precede cleanup of earlier rows.
    Empty later rows have no element actions. -/
theorem row_cleanup {m : Memory} {outer row : Addr} {matrix inner : Block}
    {before after completed : Array Addr}
    (ho : m.blocks[outer.block]? = some (some matrix))
    (hs : matrix.elements = some (before.push row ++ after))
    (hr : m.blocks[row.block]? = some (some inner))
    (hd : inner.destructor = some "") (hp : inner.elements = some completed) :
    m.memberActions (.loc outer) =
      m.elementActions after ++ ("", .loc row) :: m.elementActions before ∧
    m.memberActions (.loc row) = m.elementActions completed := by
  simp [memberActions, ho, hs, hr, hd, hp, elementActions, List.filterMap_append]

/-- Finishing a record array embedded in another object transfers no
    responsibility to the current scope, even inside a temporary scope. -/
theorem finishMemberArray {m m' : Memory} {a : Addr} {b : Block} {v : Value}
    (ha : m.blocks[a.block]? = some (some b))
    (hb : b.storage = .member) (hc : b.phase = .constructing)
    (done : m.finishArray (.loc a) = .ok (m', v)) :
    v = .loc a ∧ m'.scopes = m.scopes ∧
    m'.blocks[a.block]? = some (some { b with phase := .live, scalarPrefix := none }) := by
  by_cases h : a.block = 0
  · simp [finishArray, building, storageAt, h] at done
    cases done
  have bound := (Array.getElem?_eq_some_iff.mp ha).choose
  have hl : m.storageAt a = .ok b := by simp [storageAt, h, ha]
  cases he : b.elements with
  | none =>
    have bad : m.building (.loc a) = .error (.unsupported "expected a record array") := by
      simp [building, hl, Bind.bind, Except.bind, he, hc]
      rfl
    rw [finishArray, bad] at done
    contradiction
  | some xs =>
    have good : m.building (.loc a) = .ok (a, b, false, xs) := by
      simp [building, hl, Bind.bind, Except.bind, hb, he, hc]
      rfl
    rw [finishArray, good] at done
    simp [Bind.bind, Except.bind, hb] at done
    split at done <;> cases done
    simp [bound, he, hb]

/-- Exception storage starts at a fresh block and belongs to no lexical
    scope, so popping an initiating handler cannot destroy it. -/
theorem newException_fresh {m m' : Memory} {ty : Ty} {v obj : Value}
    (h : m.newException ty v = .ok (m', obj)) :
    obj = .loc ⟨m.blocks.size, 0⟩ ∧ m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size + 1 := by
  unfold newException at h
  split at h <;> try contradiction
  all_goals
    simp [reserve] at h
    split at h <;> cases h <;> simp

/-- Fresh storage hides any previous declaration with this name. The
    declaration is already addressable, but neither a read nor an assignment
    to that same location can observe or start its lifetime. -/
theorem reserveLocal_spec {m m' : Memory} {x : Param} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocal x = .ok (m', a)) (v : Value) :
    a = ⟨m.blocks.size, 0⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
    m'.lookup x.id = .ok (.loc a) ∧ m'.phaseAt a.block = some .reserved ∧
    m'.address (.loc a) = .ok (.ptr a) ∧
    m'.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    m'.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, name, hs] at h
  · contradiction
  cases h
  simp [address, lookup, phaseAt, load, write, element, storageAt, Nat.ne_of_gt nonempty,
    accessFault, cellPhase, List.lookup_cons_self]
  exact ⟨rfl, rfl⟩

theorem reserveLocal_block {m mid : Memory} {x : Param} {a : Addr}
    (h : m.reserveLocal x = .ok (mid, a)) :
    ∃ b, mid.blocks[a.block]? = some (some b) ∧ b.size = 1 ∧
      b.scalarPrefix = none ∧ b.arraySite = none ∧ b.phase = .reserved := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, name, hs] at h
  · contradiction
  cases h
  simp

/-- Allocation preserves *all* old storage, including tombstones. -/
theorem reserveLocal_preserves {m m' : Memory} {x : Param} {a : Addr}
    (h : m.reserveLocal x = .ok (m', a)) {j : Nat} (old : j < m.blocks.size) :
    m'.blocks[j]? = m.blocks[j]? := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, name, hs] at h
  · contradiction
  cases h
  simp [Array.getElem?_push, old, Nat.ne_of_lt old]

/-- A local array receives fresh storage and a single lexical owner.
    Its initial prefix is empty and its name shadows earlier bindings. -/
theorem reserveLocalArray_spec {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    a = ⟨m.blocks.size, 0⟩ ∧
    mid.blocks = m.blocks.push (some {
      storage := .auto, phase := .constructing, scalarPrefix := some 0,
      size := n, ty := some t, fill := .uninit, cells := ∅ }) ∧
    ∃ s rest, m.scopes = s :: rest ∧
      mid.scopes = {s with names := (id, a) :: s.names, owned := a.block :: s.owned} :: rest := by
  by_cases limit : 4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size
  · simp [reserveLocalArray, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocalArray, reserve, limit, name, hs] at h
  · contradiction
  cases h
  exact ⟨rfl, rfl, _, _, rfl, rfl⟩

theorem reserveLocalArray_lookup {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    mid.lookup id = .ok (.loc a) := by
  obtain ⟨_, _, _, _, _, scopes⟩ := reserveLocalArray_spec h
  simp [lookup, scopes, List.lookup_cons_self]
  rfl

/-- [basic.scope.pdecl]/1, [basic.life]/1. The fresh array has a name
    but no initialized elements. All older storage stays intact. -/
theorem reserveLocalArray_before {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    mid.phaseAt a.block = some .constructing ∧
    (∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?) ∧
    ∀ i, i < n → ∀ v,
      mid.load (.loc ⟨a.block, i⟩) = .error (.ub "array element outside its lifetime") ∧
      mid.write (.loc ⟨a.block, i⟩) v = .error (.ub "array element outside its lifetime") := by
  obtain ⟨rfl, fresh, _⟩ := reserveLocalArray_spec h
  have nz := Nat.ne_of_gt nonempty
  have present := congrArg (fun bs => bs[m.blocks.size]?) fresh
  simp at present
  refine ⟨by simp [phaseAt, nz, present], ?_, ?_⟩
  · intro j old
    simp [fresh, Array.getElem?_push, old, Nat.ne_of_lt old]
  · intro i hi v
    exact scalar_before_lifetime (a := ⟨m.blocks.size, i⟩) nz present hi rfl (Nat.zero_le i) v

/-- Completing an automatic array requires its exact construction prefix,
    marks the whole array live and discharges the initialization authority. -/
theorem fillScalarTail_auto {m out : Memory} {a : Addr} {b : Block} {n : Nat} {v : Value}
    (present : m.blocks[a.block]? = some (some b)) (localArray : b.storage = .auto)
    (h : m.fillScalarTail a n v = .ok out) :
    b.phase = .constructing ∧ b.scalarPrefix = some n ∧ n ≤ b.size ∧
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    out.blocks[a.block]? = some (some { b with
      cells := b.cells.filter (fun i _ => i < n), fill := v, scalarPrefix := none, phase := .live }) ∧
    ∀ j w, out.fillScalarTail a j w = .error (.unsupported "invalid scalar array suffix") := by
  by_cases null : a.block = 0
  · simp [fillScalarTail, storageAt, null] at h
    contradiction
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  simp [fillScalarTail, storageAt, null, present, localArray, Bind.bind, Except.bind] at h
  split at h <;> cases h
  rename_i valid
  obtain ⟨⟨⟨⟨_, ⟨phase, progress⟩⟩, _⟩, _⟩, count⟩ := valid
  refine ⟨phase, progress, count, rfl, by simp, ?_, by simp [bound, localArray], ?_⟩
  · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
  · intro j w
    simp [fillScalarTail, storageAt, null, bound, Bind.bind, Except.bind]
    rfl

/-- [dcl.init]/7.2–3, [basic.indet]/1–2. Any element can receive its first
    value without reading the old contents. The write changes neither
    other elements nor allocation identities or lexical bindings. -/
structure IndeterminateArray (m : Memory) (a : Addr) (n : Nat) : Prop where
  read : ∀ i, i < n → m.load (.loc ⟨a.block, i⟩) = .error (.ub "read of indeterminate value")
  write : ∀ i, i < n → ∀ v, v ≠ .uninit → ∃ out,
    m.write (.loc ⟨a.block, i⟩) v = .ok out ∧ out.load (.loc ⟨a.block, i⟩) = .ok v ∧
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∀ j, j < n → j ≠ i → out.load (.loc ⟨a.block, j⟩) = m.load (.loc ⟨a.block, j⟩)

theorem indeterminateArray_of_cells {m : Memory} {a : Addr} {b : Block}
    (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (live : b.phase = .live) (complete : b.scalarPrefix = none)
    (empty : ∀ i, i < b.size → b.cells.getD i b.fill = .uninit) :
    IndeterminateArray m a b.size := by
  constructor
  · intro i hi
    simp [load, element, storageAt, nz, present, hi, accessFault, cellPhase, live, complete, empty i hi]
  · intro i hi v det
    let out := {m with
      blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert i v})}
    have store : m.write (.loc ⟨a.block, i⟩) v = .ok out := by
      simp [write, element, storageAt, nz, present, hi, accessFault, cellPhase, live, complete, out]
    refine ⟨out, store, load_write store det, rfl, by simp [out], ?_, ?_⟩
    · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
    · intro j hj ne
      obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp present
      simp [out, load, element, storageAt, nz, bound, get, hj, accessFault, cellPhase,
        live, complete, Std.TreeMap.getD_insert, Ne.symm ne]

/-- A fresh local array can always complete default initialization.
    Completion uses a sparse fill, retains the new binding and touches
    no neighboring block. No premise assumes a successful fill. -/
theorem reserveLocalArray_default {m mid : Memory} {id : String} {t : Ty} {n : Nat} {a : Addr}
    (nonempty : 0 < m.blocks.size) (h : m.reserveLocalArray id t n = .ok (mid, a)) :
    ∃ out, mid.fillScalarTail a 0 .uninit = .ok out ∧ out.lookup id = .ok (.loc a) ∧
      out.phaseAt a.block = some .live ∧ out.scopes = mid.scopes ∧
      out.blocks.size = mid.blocks.size ∧
      (∀ j, j ≠ a.block → out.blocks[j]? = mid.blocks[j]?) ∧
      IndeterminateArray out a n := by
  obtain ⟨rfl, fresh, _⟩ := reserveLocalArray_spec h
  have nz := Nat.ne_of_gt nonempty
  have present := congrArg (fun bs => bs[m.blocks.size]?) fresh
  simp at present
  obtain ⟨out, done⟩ : ∃ out, mid.fillScalarTail ⟨m.blocks.size, 0⟩ 0 .uninit = .ok out := by
    simp [fillScalarTail, storageAt, nz, present, Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨_, _, _, scopes, size, other, after, _⟩ := fillScalarTail_auto present rfl done
  refine ⟨out, done, ?_, by simp [phaseAt, nz, after], scopes, size, other, ?_⟩
  · simpa [lookup, scopes] using reserveLocalArray_lookup h
  · exact indeterminateArray_of_cells nz after rfl rfl (by
      intro i _
      simp [Std.TreeMap.getD_filter])

/-- [basic.life]/1. Both explicit and vacuous initialization start the
    lifetime and preserve the frame. Only the former supplies a value. -/
theorem initScalar_effect {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initScalar a v = .ok m') :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧
    m'.load (.loc a) = (match (generalizing := false) v with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x) ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? := by
  by_cases hz : a.block = 0
  · simp [initScalar, element, storageAt, hz, Bind.bind, Except.bind] at h
  cases hb : m.blocks[a.block]? with
  | none => simp [initScalar, element, storageAt, hz, hb, Bind.bind, Except.bind] at h
  | some entry =>
    cases entry with
    | none => simp [initScalar, element, storageAt, hz, hb, Bind.bind, Except.bind] at h
    | some b =>
      obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
      by_cases within : a.index < b.size
      · simp [initScalar, element, storageAt, hz, hb, within, Bind.bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i ready
        cases h
        simp [phaseAt, address, initScalar, load, element, storageAt, accessFault, cellPhase,
          hz, get, bound, ready, Bind.bind, Except.bind, Std.TreeMap.getD_insert_self]
        exact ⟨fun _ => rfl, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩
      · simp [initScalar, element, storageAt, hz, hb, within, Bind.bind, Except.bind] at h

/-- A successful scalar initialization preserves names, ownership and
    address identity. It changes only the targeted cell and cannot repeat. -/
theorem initScalar_spec {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initScalar a v = .ok m') (determinate : v ≠ .uninit) :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧ m'.load (.loc a) = .ok v ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? := by
  cases v <;> first | exact initScalar_effect h | contradiction

/-- [dcl.init]/7.3, [basic.indet]/1–2. A default-initialized scalar is
    live and addressable. Reading its indeterminate value is a distinct
    fault from accessing storage outside the object's lifetime. -/
theorem initScalar_uninit {m m' : Memory} {a : Addr}
    (h : m.initScalar a .uninit = .ok m') :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧
    m'.load (.loc a) = .error (.ub "read of indeterminate value") ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? :=
  initScalar_effect h

/-- An ordinary write to a complete live scalar does not read the old
    contents. This includes the first store after vacuous initialization. -/
theorem writeScalar_ready {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (live : b.phase = .live) (v : Value) :
    let out := {m with
      blocks := m.blocks.setIfInBounds a.block (some {b with cells := b.cells.insert 0 v})}
    m.write (.loc a) v = .ok out ∧ out.address (.loc a) = .ok (.ptr a) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  simp [write, address, element, storageAt, accessFault, cellPhase, get, nz, start, size,
    single, direct, live, bound, Bind.bind, Except.bind]
  rfl

/-- The gap before initialization, including a reuse interval, permits
    address formation but no load or store of this scalar. -/
theorem inactive_scalar {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (inactive : b.phase ≠ .live) (v : Value) :
    m.address (.loc a) = .ok (.ptr a) ∧
    m.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    m.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  simp [address, load, write, element, storageAt, accessFault, cellPhase, hb, nz, start,
    size, single, direct, inactive, Bind.bind, Except.bind]
  rfl

/-- The initialized object keeps the exact slot and generation selected
    at reservation. No new allocation or second generation is needed. -/
theorem initScalar_ready {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (ready : b.phase = .reserved) (v : Value) :
    ∃ out, m.initScalar a v = .ok out ∧
      out.blocks[a.block]? = some (some {b with phase := .live, cells := b.cells.insert 0 v}) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  simp [initScalar, element, storageAt, get, nz, start, size, single, ready,
    Bind.bind, Except.bind, pure, Except.pure, bound]

/-- A destructor starts exactly once. Class lifetime ends at this boundary,
    while the storage, fields and ownership remain available to its body. -/
theorem beginDestruction_spec {m m' : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b))
    (h : m.beginDestruction (.loc a) = .ok m') :
    b.phase = .live ∧ m'.phaseAt a.block = some .destroying ∧ m'.scopes = m.scopes ∧
    m'.blocks[a.block]? = some (some { b with phase := .destroying }) ∧
    m'.beginDestruction (.loc a) = .error (.ub "destructor already running") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases hz : a.block = 0
  · simp [beginDestruction, storageAt, hz, Bind.bind, Except.bind] at h
  simp [beginDestruction, storageAt, hz, hb, Bind.bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i live
  have live' : b.phase = .live := by cases hp : b.phase <;> rw [hp] at live <;> first | contradiction | rfl
  cases h
  simp_all [beginDestruction, phaseAt, storageAt, Bind.bind, Except.bind]
  rfl

/-- The register continuation publishes the completed class at its original
    address. Earlier completions follow it, even when they were allocated later. -/
theorem registration_spec {m : Memory} {a : Addr} {b : Block} {s : Scope} {ss : List Scope}
    (hs : m.scopes = s :: ss) (hb : m.blocks[a.block]? = some (some b))
    (hc : b.phase = .constructing) (nz : a.block ≠ 0) (first : a.index = 0) (d : String) :
    let out := m.onExit d (.loc a)
    out.phaseAt a.block = some .live ∧
    out.blocks[a.block]? = some (some { b with phase := .live, scalarPrefix := none }) ∧
    out.actions.head? = some (d, .loc a) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  cases a with
  | mk block index =>
    change index = 0 at first
    subst index
    have yes : (Phase.constructing == Phase.constructing) = true := rfl
    have self : (Value.loc ⟨block, 0⟩ == Value.loc ⟨block, 0⟩) = true := by
      change (block == block && (0 : Nat) == 0) = true
      simp
    simp [onExit, hs, markLive, phaseAt, nz, actions, schedule, bound, get, hc,
      yes, show (Phase.live != Phase.ended) = true from rfl, interleaveExits, self]

private theorem clear_preserves_tombstone {bs : Array (Option Block)} {dead : Nat}
    (id : Nat) (h : bs[dead]? = some none) :
    (bs.setIfInBounds id none)[dead]? = some none := by
  by_cases eq : id = dead
  · subst id
    obtain ⟨within, _⟩ := Array.getElem?_eq_some_iff.mp h
    simp [within]
  · rw [Array.getElem?_setIfInBounds_ne eq, h]

/-- Retirement first clears its own slot and then visits the owned subobjects.
    A descendant cannot revive a slot, even in a cyclic ownership graph. -/
private theorem retire_clears (fuel : Nat) (bs : Array (Option Block)) (id dead : Nat)
    (h : bs[dead]? = some none ∨ (0 < fuel ∧ id = dead ∧ dead < bs.size)) :
    (retire fuel bs id)[dead]? = some none := by
  induction fuel generalizing bs id with
  | zero => simpa [retire] using h
  | succ fuel ih =>
    rw [retire]
    cases he : bs[id]? with
    | none =>
      rcases h with h | ⟨_, rfl, within⟩
      · exact h
      · simp [within] at he
    | some entry =>
      cases entry with
      | none =>
        rcases h with h | ⟨_, rfl, _⟩
        · exact h
        · exact he
      | some b =>
        have cleared : (bs.setIfInBounds id none)[dead]? = some none := by
          rcases h with h | ⟨_, rfl, within⟩
          · exact clear_preserves_tombstone id h
          · simp [within]
        refine List.foldlRecOn (motive := fun xs : Array (Option Block) =>
          xs[dead]? = some none) b.fields _ ?_ ?_
        · refine Array.foldl_induction (fun _ xs : _ => xs[dead]? = some none) ?_ ?_
          · cases b.whole with
            | none => exact cleared
            | some a => exact clear_preserves_tombstone a.block cleared
          · intro i xs hx
            exact ih xs _ (.inl hx)
        · intro xs hx f _
          cases f.binding with
          | none => exact hx
          | some a =>
            by_cases ref : f.isRef
            · simpa [ref] using hx
            · simpa [ref] using ih xs a.block (.inl hx)

theorem retire_preserves_tombstone (fuel : Nat) (bs : Array (Option Block))
    (id dead : Nat) (h : bs[dead]? = some none) :
    (retire fuel bs id)[dead]? = some none :=
  retire_clears fuel bs id dead (.inl h)

/-- Finishing destruction of another object cannot reopen an expired block. -/
theorem endRecord_preserves_tombstone (m : Memory) (obj : Value) (dead : Nat)
    (h : m.blocks[dead]? = some none) :
    (m.endRecord obj).blocks[dead]? = some none := by
  cases obj <;> try exact h
  case loc a => exact retire_preserves_tombstone m.blocks.size m.blocks a.block dead h

/-- Ending an allocated record marks the block as ended, including when
    an earlier cleanup has already retired the same block. -/
theorem endRecord_tombstone (m : Memory) (a : Addr) (within : a.block < m.blocks.size) :
    (m.endRecord (.loc a)).blocks[a.block]? = some none :=
  retire_clears m.blocks.size m.blocks a.block a.block
    (.inr ⟨Nat.zero_lt_of_lt within, rfl, within⟩)

theorem endRecord_ended (m : Memory) (a : Addr) (nonnull : a.block ≠ 0)
    (within : a.block < m.blocks.size) :
    (m.endRecord (.loc a)).phaseAt a.block = some .ended := by
  simp [phaseAt, nonnull, endRecord_tombstone m a within]

/-- Finishing an embedded object retains its block and its previous
    address. All cells, including a previously live array prefix, now
    reject value access. All other storage identities are unchanged. -/
theorem finish_member_spec {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (hm : b.storage = .member)
    (nz : a.block ≠ 0) (v : Value) :
    let out := m.finishDestruction (.loc a)
    out.phaseAt a.block = some .ended ∧
    out.blocks[a.block]? = some (some {b with phase := .ended, destructor := none, scalarPrefix := none}) ∧
    (∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
    ∀ i, i < b.size →
      out.address (.loc ⟨a.block, i⟩) = .ok (.ptr (b.arraySite.getD ⟨a.block, i⟩)) ∧
      out.load (.loc ⟨a.block, i⟩) = .error (.ub "object outside its lifetime") ∧
      out.write (.loc ⟨a.block, i⟩) v = .error (.ub "object outside its lifetime") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  dsimp only
  simp only [finishDestruction, hb, ite_eq_left hm]
  refine ⟨by simp [phaseAt, nz, bound], by simp [bound], ?_, ?_⟩
  · exact fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)
  · intro i hi
    simp [address, load, write, accessFault, cellPhase, element, storageAt,
      nz, bound, hi, Bind.bind, Except.bind]
    rfl

/-- An ended record cannot be a member access receiver or a new
    destruction target, even when its storage is still allocated. -/
theorem ended_inaccessible {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (he : b.phase = .ended)
    (nz : a.block ≠ 0) (first : a.index = 0) (within : 0 < b.size) (id : String) :
    m.member (.loc a) id = .error (.ub "object outside its lifetime") ∧
    m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
  simp [member, recordAt, beginDestruction, element, storageAt, hb, he, nz, first,
    within, Bind.bind, Except.bind]
  exact ⟨rfl, rfl⟩

/-- In the gap before a replacement constructor begins, an address can
    still designate storage. It cannot select members or begin destruction. -/
theorem reserved_inaccessible {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (he : b.phase = .reserved)
    (nz : a.block ≠ 0) (first : a.index = 0) (within : 0 < b.size) (id : String) :
    m.member (.loc a) id = .error (.ub "object outside its lifetime") ∧
    m.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
  simp [member, recordAt, beginDestruction, element, storageAt, hb, he, nz, first,
    within, Bind.bind, Except.bind]
  exact ⟨rfl, rfl⟩

/-- Finishing the complete owner releases its own address as well.
    A later designation cannot succeed via retained storage. -/
theorem finish_owner_released {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (hm : b.storage ≠ .member)
    (nz : a.block ≠ 0) :
    let out := m.finishDestruction (.loc a)
    out.blocks[a.block]? = some none ∧
    out.deref (.ptr a) = .error (.ub "object outside its lifetime") := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  have gone := m.endRecord_tombstone a bound
  simp [finishDestruction, hb, hm, gone, deref, element, storageAt, nz, Bind.bind, Except.bind]

/-- [expr.new]/23. Reservation appends one fresh block with an empty live
    prefix. Only the current scope acquires ownership, without any exit
    action, so even a zero bound needs no element or destructor traversal. -/
theorem reserveScalarArray_spec {m m' : Memory} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveScalarArray t n = .ok (m', a)) :
    a = ⟨m.blocks.size, 0⟩ ∧
    m'.blocks = m.blocks.push (some {
      storage := .dynamic true, phase := .constructing, scalarPrefix := some 0,
      size := n, ty := some t, fill := .uninit, cells := ∅ }) ∧
    ∃ s rest, m.scopes = s :: rest ∧
      m'.scopes = { s with owned := a.block :: s.owned } :: rest := by
  by_cases allowed : scalarElement t = true
  · cases hs : m.scopes <;> simp [reserveScalarArray, allowed, hs, reserve] at h
    split at h <;> cases h
    exact ⟨rfl, rfl, _, _, rfl, rfl⟩
  · simp [reserveScalarArray, allowed] at h
    contradiction

/-- The array bound exception has its own identity, outside lexical
    ownership. The handler releases that identity on its final exit. -/
theorem newLengthException_fresh {m m' : Memory} {obj : Value}
    (h : m.newLengthException = .ok (m', obj)) :
    obj = .loc ⟨m.blocks.size, 0⟩ ∧ m'.scopes = m.scopes ∧
    m'.blocks = m.blocks.push (some {
      storage := .exception, ty := some lengthExceptionTy, size := 1,
      fill := .uninit, cells := ∅ }) ∧
    (m'.endException obj).blocks[m.blocks.size]? = some none := by
  simp [newLengthException, reserve] at h
  split at h <;> cases h
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [endException, expire]
  apply retire_clears
  exact .inr ⟨by simp, rfl, by simp⟩

/-- Only the exact completed prefix can be extended by the sparse
    suffix update. The operation keeps the same dynamic storage and
    rollback obligation while marking every remaining cell live. -/
theorem fillScalarTail_dynamic {m m' : Memory} {a : Addr} {b : Block} {n : Nat} {v : Value}
    (present : m.blocks[a.block]? = some (some b)) (dyn : b.storage = .dynamic true)
    (h : m.fillScalarTail a n v = .ok m') :
    b.phase = .constructing ∧ b.scalarPrefix = some n ∧ n ≤ b.size ∧
    m'.scopes = m.scopes ∧ m'.blocks[a.block]? = some (some { b with
      cells := b.cells.filter (fun i _ => i < n), fill := v, scalarPrefix := none, phase := .live }) := by
  by_cases null : a.block = 0
  · simp [fillScalarTail, storageAt, null] at h
    contradiction
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  simp [fillScalarTail, storageAt, null, present, dyn, Bind.bind, Except.bind] at h
  split at h <;> cases h
  rename_i valid
  obtain ⟨⟨⟨⟨_, ⟨⟨⟨constructing, progress⟩, _⟩, _⟩⟩, _⟩, _⟩, count⟩ := valid
  exact ⟨constructing, progress, count, rfl, by simp [bound, dyn]⟩

/-- The successful new-expression transfers no cells. Its live, deletable
    allocation is detached from the current scope's rollback list. -/
theorem releaseScalarArray_spec {m m' : Memory} {a : Addr}
    (h : m.releaseScalarArray a = .ok m') :
    m'.blocks = m.blocks ∧ m'.phaseAt a.block = some .live ∧
    m'.deletingArray (.ptr a) = .ok none ∧
    ∃ s rest, m.scopes = s :: rest ∧ a.block ∈ s.owned ∧
      m'.scopes = { s with owned := s.owned.filter (· != a.block) } :: rest := by
  by_cases null : a.block = 0
  · simp [releaseScalarArray, storageAt, null] at h
    contradiction
  cases present : m.blocks[a.block]? with
  | none => simp [releaseScalarArray, storageAt, null, present] at h; contradiction
  | some slot =>
    cases slot with
    | none => simp [releaseScalarArray, storageAt, null, present] at h; contradiction
    | some b =>
      cases hs : m.scopes <;>
        simp [releaseScalarArray, storageAt, null, present, hs, Bind.bind, Except.bind] at h
      · split at h <;> contradiction
      split at h <;> try contradiction
      split at h <;> cases h
      rename_i s rest valid owns
      obtain ⟨⟨⟨⟨⟨⟨⟨first, dyn⟩, live⟩, _⟩, _⟩, scalar⟩, _⟩, _⟩ := valid
      have phase : b.phase = .live := by
        cases hp : b.phase <;> simp [hp] at live ⊢ <;> contradiction
      have kind : b.storage = .dynamic true := by
        cases hk : b.storage <;> simp [hk] at dyn ⊢ <;> try contradiction
        cases ‹Bool› <;> cases dyn
        rfl
      refine ⟨rfl, by simp [phaseAt, null, present, phase], ?_, _, _, rfl, owns, rfl⟩
      have nz : (a == Addr.null) = false := by
        change (a.block == 0 && a.index == 0) = false
        simp [null]
      simp [deletingArray, deleteTarget, storageAt, null, present, phase, kind, first, nz,
        show (Phase.live == Phase.destroying) = false from rfl,
        show (Phase.live != Phase.live) = false from rfl,
        show (Storage.dynamic true != Storage.dynamic true) = false from rfl,
        Bind.bind, Except.bind, Pure.pure, Except.pure, scalar]

/-- A cleanup may follow an alias to a different owner. At any other
    allocated slot its only possible effect is to leave a tombstone. -/
private theorem retire_frame (fuel : Nat) (bs : Array (Option Block)) (id j : Nat)
    (b : Block) (h : bs[j]? = some (some b) ∨ bs[j]? = some none) :
    (retire fuel bs id)[j]? = some (some b) ∨ (retire fuel bs id)[j]? = some none := by
  let P := fun xs : Array (Option Block) => xs[j]? = some (some b) ∨ xs[j]? = some none
  have clear (xs : Array (Option Block)) (i : Nat) (hx : P xs) : P (xs.setIfInBounds i none) := by
    by_cases eq : i = j
    · subst i
      have within : j < xs.size := by
        rcases hx with hx | hx <;> exact (Array.getElem?_eq_some_iff.mp hx).choose
      exact .inr (by simp [within])
    · unfold P
      rw [Array.getElem?_setIfInBounds_ne eq]
      exact hx
  induction fuel generalizing bs id with
  | zero => exact h
  | succ fuel ih =>
    rw [retire]
    split
    · exact h
    · exact h
    · rename_i owner _
      refine List.foldlRecOn (motive := P) owner.fields _ ?_ ?_
      · refine Array.foldl_induction (fun _ xs => P xs) ?_ ?_
        · cases owner.whole with
          | none => exact clear bs id h
          | some a => exact clear _ a.block (clear bs id h)
        · intro i xs hx
          exact ih xs _ hx
      · intro xs hx f _
        cases f.binding with
        | none => exact hx
        | some a =>
          by_cases ref : f.isRef
          · simpa [ref] using hx
          · simpa [ref] using ih xs a.block hx

/-- [expr.new]/25. Exiting with a provisional dynamic array always
    retires it, even when newer temporaries precede it in the scope.
    No assumption about the number of initialized elements is needed. -/
theorem leave_dynamic_array {m : Memory} {s : Scope} {rest : List Scope} {id : Nat} {b : Block}
    (hs : m.scopes = s :: rest) (owner : id ∈ s.owned)
    (present : m.blocks[id]? = some (some b)) (dyn : b.storage = .dynamic true) :
    m.leave.blocks[id]? = some none := by
  let step (mem : Memory) (i : Nat) :=
    match mem.blocks[i]? with
    | some (some {storage := .member, ..}) => mem
    | _ => mem.expire i
  let dead := fun mem : Memory => mem.blocks[id]? = some none
  have stays (mem : Memory) (i : Nat) (h : dead mem) : dead (step mem i) := by
    unfold step
    split
    · exact h
    · exact retire_preserves_tombstone _ _ _ _ h
  suffices ∀ ids : List Nat, ∀ mem : Memory,
      (mem.blocks[id]? = some (some b) ∧ id ∈ ids) ∨ dead mem →
      dead (ids.foldl step mem) by
    rw [leave, hs]
    exact this s.owned {m with scopes := rest} (.inl ⟨present, owner⟩)
  intro ids
  induction ids with
  | nil =>
    intro mem h
    simpa using h
  | cons i ids ih =>
    intro mem h
    apply ih
    rcases h with ⟨alive, owns⟩ | past
    · rcases List.mem_cons.mp owns with rfl | later
      · right
        have bound := (Array.getElem?_eq_some_iff.mp alive).choose
        have same : step mem id = mem.expire id := by
          unfold step
          rw [alive]
          split
          · rename_i bad
            cases bad
            contradiction
          · rfl
        rw [same]
        exact retire_clears _ _ _ _ (.inr ⟨Nat.zero_lt_of_lt bound, rfl, bound⟩)
      · unfold step
        split
        · exact .inl ⟨alive, later⟩
        · rcases retire_frame mem.blocks.size mem.blocks i id b (.inl alive) with now | gone
          · exact .inl ⟨now, later⟩
          · exact .inr gone
    · exact .inr (stays mem i past)

/-- In particular, throwing in the very first initializer releases even
    an array whose elements have never started their lifetimes. -/
theorem reserveScalarArray_rollback {m m' : Memory} {t : Ty} {n : Nat} {a : Addr}
    (h : m.reserveScalarArray t n = .ok (m', a)) :
    m'.leave.blocks[a.block]? = some none := by
  obtain ⟨rfl, appended, s, rest, _, scopes⟩ := reserveScalarArray_spec h
  have fresh := congrArg (fun bs => bs[m.blocks.size]?) appended
  simp at fresh
  exact leave_dynamic_array scopes List.mem_cons_self fresh rfl

end Memory
end Theseus
