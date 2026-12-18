import Theseus.Syntax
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
  | ptr (a : Addr)
  | loc (a : Addr)
  | unit
  | uninit
  | list (items : List Value)
  deriving Repr, BEq, Inhabited

inductive Fault where
  | ub (msg : String)
  | unsupported (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Storage where
  | auto
  | member
  | destroying
  | dynamic (isArray : Bool)
  deriving Repr, BEq, Inhabited

/-- Reference members name someone else's object. An empty binding is a reference
    whose initializer has not yet completed. -/
structure Member where
  id : String
  isRef : Bool
  binding : Option Addr
  deriving Repr, Inhabited

/-- Sparse default values avoid allocating host memory for every element of new T[n]. -/
structure Block where
  storage : Storage
  ty : Option Ty := none
  size : Nat
  fill : Value
  cells : Std.TreeMap Nat Value
  fields : List Member := []
  /-- Owner identity and LP64 byte offset for a direct scalar member. -/
  position : Option (Nat × Nat) := none
  destructor : Option String := none
  deriving Repr, Inhabited

structure Scope where
  names : List (String × Addr) := []
  owned : List Nat := []
  exits : List (String × Value) := []
  deriving Repr, Inhabited

structure Memory where
  /-- Index zero and expired objects have no live block. Never reuse an index. -/
  blocks : Array (Option Block) := #[none]
  scopes : List Scope := [{}]
  deriving Repr, Inhabited

namespace Memory

def enter (m : Memory) : Memory := { m with scopes := {} :: m.scopes }

private def expire (m : Memory) (id : Nat) : Memory :=
  match m.blocks[id]? with
  | none | some none => m
  | some (some b) =>
    let blocks := b.fields.foldl (fun bs f =>
      match f.binding with
      | some a => if f.isRef then bs else bs.setIfInBounds a.block none
      | none => bs) m.blocks
    { m with blocks := blocks.setIfInBounds id none }

/-- Only storage owned by the scope expires. A reference does not own its referent. -/
def leave (m : Memory) : Memory :=
  match m.scopes with
  | [] => m
  | s :: rest => s.owned.foldl expire { m with scopes := rest }

def lookup (m : Memory) (id : String) : Except Fault Value := do
  let some a := m.scopes.findSome? (fun s => s.names.lookup id)
    | throw (.unsupported s!"no active declaration for {id}")
  return .loc a

private def live (m : Memory) (a : Addr) : Except Fault Block :=
  if a.block = 0 then .error (.ub "null pointer")
  else match m.blocks[a.block]? with
  | some (some b) => .ok b
  | _ => .error (.ub "object outside its lifetime")

private def element (m : Memory) (a : Addr) : Except Fault Block :=
  match m.live a with
  | .error f => .error f
  | .ok b =>
    if a.index < b.size then .ok b else .error (.ub "out-of-bounds access")

def load (m : Memory) (v : Value) : Except Fault Value :=
  match v with
  | .loc a =>
    match m.element a with
    | .error f => .error f
    | .ok b =>
      match b.cells.getD a.index b.fill with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x
  | _ => .error (.unsupported "load requires a glvalue")

def write (m : Memory) (loc val : Value) : Except Fault Memory :=
  match loc with
  | .loc a =>
    match m.element a with
    | .error f => .error f
    | .ok b =>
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
private def reserve (m : Memory) (kind : Storage) (size : Nat) (vs : List Value)
    (fill : Value) (ty : Option Ty := none)
    (position : Option (Nat × Nat) := none) : Except Fault (Memory × Addr) := do
  if size >= 2^32 || m.blocks.size >= 2^31 then
    throw (.unsupported "abstract allocation limit")
  if vs.length > size then throw (.unsupported "initializer exceeds allocation")
  let cells := Std.TreeMap.ofList (vs.zipIdx.map Prod.swap)
  let b := { storage := kind, ty, size, fill, cells, position : Block }
  return ({ m with blocks := m.blocks.push (some b) }, ⟨m.blocks.size, 0⟩)

def bind (m : Memory) (id : String) (isRef : Bool) (v : Value)
    (ty : Option Ty := none) : Except Fault Memory := do
  if isRef then
    let .loc a := v | throw (.unsupported "reference requires a glvalue")
    let _ ← m.element a
    m.name id a false
  else
    let (m', a) ← m.reserve .auto 1 [v] .uninit ty
    m'.name id a true

/-- Materialize a scalar prvalue without introducing a name. -/
def materialize (m : Memory) (ty : Ty) (val : Value) : Except Fault (Memory × Value) := do
  let s :: rest := m.scopes | throw (.unsupported "temporary outside scope")
  let (m', a) ← m.reserve .auto 1 [val] .uninit (some ty)
  return ({ m' with scopes := { s with owned := a.block :: s.owned } :: rest }, .loc a)

/-- Transfer a directly initialized result or lifetime-extended temporary to
    its destination scope. A subobject keeps its complete object alive. -/
def promote (m : Memory) (obj : Value) : Except Fault Memory := do
  let .loc a := obj | throw (.unsupported "lifetime extension requires a glvalue")
  let _ ← m.element a
  let inner :: outer :: rest := m.scopes | throw (.unsupported "no enclosing scope")
  let some id := inner.owned.find? (fun id =>
    id == a.block || match m.blocks[id]? with
      | some (some b) => b.fields.any (fun f => !f.isRef && f.binding == some a)
      | _ => false)
    | throw (.unsupported "temporary is not owned by this scope")
  let (moves, stays) := inner.exits.partition (fun p => p.2 == .loc ⟨id, 0⟩)
  let inner' := { inner with owned := inner.owned.erase id, exits := stays }
  let outer' := { outer with owned := id :: outer.owned, exits := moves ++ outer.exits }
  return { m with scopes := inner' :: outer' :: rest }

/-- LP64 sizes and natural alignments for supported scalar fields.
    A reference occupies a pointer slot without creating a referent. -/
private def scalarBytes : Ty → Nat
  | .bool => 1
  | .int | .uint => 4
  | _ => 8

/-- Only comparisons use byte positions. Arithmetic and access keep the
    original allocation identity, including for a one-past pointer. -/
private def memberPosition (m : Memory) (a : Addr) : Option (Nat × Nat) := do
  let some b ← m.blocks[a.block]? | none
  let (owner, start) ← b.position
  let ty ← b.ty
  return (owner, start + a.index * scalarBytes ty)

def relative (m : Memory) (a b : Addr) : Option (Nat × Nat) := do
  if a.block == b.block then return (a.index, b.index)
  let (owner, x) ← m.memberPosition a
  let (owner', y) ← m.memberPosition b
  guard (owner == owner')
  return (x, y)

theorem relative_self (m : Memory) (a : Addr) :
    m.relative a a = some (a.index, a.index) := by simp [relative]

/-- Reserve independent member objects in declaration order, without running any
    initializer. The owner object keeps them alive across constructor calls. -/
def record (m : Memory) (fields : List Param) (ty : Option Ty := none) :
    Except Fault (Memory × Value) := do
  let s :: rest := m.scopes | throw (.unsupported "object outside scope")
  let (m', a) ← m.reserve .auto 1 [] .uninit ty
  let b ← m'.live a
  let (mem, slots, _) ← fields.foldlM (fun (mem, slots, cursor) f => do
    let width := if f.isRef then 8 else scalarBytes f.ty
    let start := ((cursor + width - 1) / width) * width
    if f.isRef then
      return (mem, ⟨f.id, true, none⟩ :: slots, start + width)
    match f.ty with
    | .record _ | .array .. | .void => throw (.unsupported "non-scalar member")
    | _ =>
      let (mem', field) ← mem.reserve .member 1 [] .uninit (some f.ty) (some (a.block, start))
      return (mem', ⟨f.id, false, some field⟩ :: slots, start + width))
    (m', ([] : List Member), 0)
  let owner := { b with fields := slots.reverse }
  let s' := { s with owned := a.block :: s.owned }
  return ({ blocks := mem.blocks.setIfInBounds a.block (some owner), scopes := s' :: rest }, .loc a)

def member (m : Memory) (obj : Value) (id : String) : Except Fault Value := do
  let .loc a := obj | throw (.unsupported "member access requires an object")
  let b ← m.element a
  let some f := b.fields.find? (·.id == id) | throw (.unsupported s!"unknown field {id}")
  let some field := f.binding | throw (.ub "use of uninitialized reference member")
  return .loc field

def initField (m : Memory) (obj : Value) (field : Param) (val : Value) : Except Fault Memory := do
  if !field.isRef then return ← m.write (← m.member obj field.id) val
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
    let loc ← mem.member src f.id
    let val ← if f.isRef then pure loc else mem.load loc
    mem.initField dst f val) m

/-- Register a completed object's destructor in reverse construction order. -/
def onExit (m : Memory) (name : String) (obj : Value) : Memory :=
  match m.scopes with
  | [] => m
  | s :: rest =>
    { m with scopes := { s with exits := (name, obj) :: s.exits } :: rest }

/-- [stmt.jump]/2. Retire intervening scalars and arrays before invoking an
    older destructor. After the last destructor, leave can retire the rest. -/
private def interleaveExits : List Nat → List (String × Value) → List (String × Value)
  | _, [] => []
  | [], pending => pending
  | id :: ids, (fn, obj) :: pending =>
    let loc := Value.loc ⟨id, 0⟩
    if obj == loc then (fn, obj) :: interleaveExits ids pending
    else ("", loc) :: interleaveExits ids ((fn, obj) :: pending)

def actions (m : Memory) : List (String × Value) :=
  match m.scopes with
  | [] => []
  | s :: _ => interleaveExits s.owned s.exits

/-- A destructor body can still access its members. Retire them after the body. -/
def endRecord (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a => m.expire a.block
  | _ => m

def array (m : Memory) (id : String) (size : Nat) (vs : List Value)
    (fill : Value := .num 0) (ty : Option Ty := none) : Except Fault Memory := do
  let (m', a) ← m.reserve .auto size vs fill ty
  m'.name id a true

def alloc (m : Memory) (isArray : Bool) (size : Nat) (vs : List Value)
    (fill : Value := .num 0) (ty : Option Ty := none) : Except Fault (Memory × Value) := do
  if !isArray && size != 1 then throw (.unsupported "invalid scalar allocation size")
  let (m', a) ← m.reserve (.dynamic isArray) size vs fill ty
  return (m', .ptr a)

/-- Transfer a completed scalar new-expression's result before its enclosing
    full-expression expires. Member identities and any escaped this pointers
    are unchanged. An empty destructor name still denotes a record. -/
def toHeap (m : Memory) (obj : Value) : Except Fault (Memory × Value) := do
  let .loc a := obj | throw (.unsupported "new requires a constructed object")
  let b ← m.element a
  let s :: rest := m.scopes | throw (.unsupported "no construction scope")
  unless a.index == 0 && b.storage == .auto && s.owned.contains a.block do
    throw (.unsupported "object outside construction scope")
  let some (fn, _) := s.exits.find? (·.2 == obj)
    | throw (.unsupported "construction has not completed")
  let s' := { s with
    owned := s.owned.erase a.block
    exits := s.exits.filter (·.2 != obj) }
  let heap := { b with storage := .dynamic false, destructor := some fn }
  return ({ blocks := m.blocks.setIfInBounds a.block (some heap), scopes := s' :: rest }, .ptr a)

private def deleteTarget (m : Memory) (isArray : Bool) (p : Value) :
    Except Fault (Option (Addr × Block)) := do
  let .ptr a := p | throw (.unsupported "delete requires a pointer")
  if a == .null then return none
  let b ← m.live a
  if a.index != 0 then throw (.ub "delete of interior pointer")
  if b.storage == .destroying then throw (.ub "destructor already running")
  if b.storage != .dynamic isArray then throw (.ub "mismatched or invalid delete")
  return some (a, b)

/-- Check single-object delete before invoking user code, while the members
    are still accessible. endRecord retires the storage after the destructor. -/
def deleting (m : Memory) (ptr : Value) : Except Fault (Option (String × Value)) := do
  let some (a, b) ← m.deleteTarget false ptr | return none
  return b.destructor.map (fun name => (name, .loc a))

/-- [class.dtor], [class.cdtor]. Entering a destructor prevents a second
    delete, while permitting member access until the body finishes. -/
def beginDestruction (m : Memory) (obj : Value) : Except Fault Memory := do
  let .loc a := obj | throw (.unsupported "expected object for destruction")
  let b ← m.element a
  if b.storage == .destroying then throw (.ub "destructor already running")
  let b' := { b with storage := .destroying }
  return { m with blocks := m.blocks.setIfInBounds a.block (some b') }

def free (m : Memory) (isArray : Bool) (p : Value) : Except Fault Memory := do
  let some (a, b) ← m.deleteTarget isArray p | return m
  if b.destructor.isSome then throw (.unsupported "record requires destructor dispatch")
  return m.expire a.block

def address (m : Memory) (loc : Value) : Except Fault Value := do
  let .loc a := loc | throw (.unsupported "address requires a glvalue")
  let _ ← m.element a
  return .ptr a

def deref (m : Memory) (p : Value) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "indirection requires a pointer")
  let _ ← m.element a
  return .loc a

/-- [expr.add] permits forming a one-past pointer, including for a scalar of extent one. -/
def offset (m : Memory) (p : Value) (delta : Int) : Except Fault Value := do
  let .ptr a := p | throw (.unsupported "offset requires a pointer")
  if a == .null && delta == 0 then return p
  let b ← m.live a
  let i := (a.index : Int) + delta
  if i < 0 || i > (b.size : Int) then throw (.ub "pointer arithmetic outside array")
  return .ptr { a with index := i.toNat }

def diff (m : Memory) (p q : Value) : Except Fault Int := do
  let .ptr a := p | throw (.unsupported "difference requires pointers")
  let .ptr b := q | throw (.unsupported "difference requires pointers")
  if a == .null && b == .null then return 0
  let _ ← m.live a
  if a.block != b.block then throw (.ub "pointer subtraction across objects")
  return (a.index : Int) - (b.index : Int)

/-- [expr.eq]/3.1 compares represented addresses. The address of the first
    element also represents the start of its enclosing array. For sibling
    members the relative offsets determine equality separately. -/
def unspecifiedEq (m : Memory) (a b : Addr) : Bool :=
  match m.blocks[a.block]?, m.blocks[b.block]? with
  | some (some x), some (some y) =>
    a.block != b.block && x.storage != .member && y.storage != .member &&
      x.size != 0 && y.size != 0 &&
      ((a.index == 0 && b.index == y.size) || (b.index == 0 && a.index == x.size))
  | _, _ => false

theorem unspecifiedEq_symm (m : Memory) (a b : Addr) :
    m.unspecifiedEq a b = m.unspecifiedEq b a := by
  unfold unspecifiedEq
  generalize m.blocks[a.block]? = x
  generalize m.blocks[b.block]? = y
  rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y) <;>
    simp [Bool.and_comm, Bool.and_assoc, Bool.and_left_comm, Bool.or_comm, bne_comm]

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
      subst m'
      unfold element live at he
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
              simp [load, element, live, hnz, hsize, hb,
                Std.TreeMap.getD_insert_self]
            · contradiction
        · contradiction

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

end Memory
end Theseus
