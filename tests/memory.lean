import Theseus.ClassIndependence
import Theseus.TreePath
import Theseus.ScalarTarget
import Theseus.DefaultDeclaration
import Theseus.ArrayDeclaration
import Theseus.ExceptionSearch
import Theseus.UnionData

open Theseus

#print axioms Memory.reference_alias
#print axioms Memory.load_write
#print axioms Memory.load_initItem
#print axioms Memory.scalar_before_lifetime
#print axioms Memory.pointer_roundtrip
#print axioms Memory.pointer_roundtrip_as
#print axioms Memory.unspecifiedEq_symm
#print axioms Memory.relative_self
#print axioms Memory.fieldActions_append
#print axioms Memory.fieldActions_reference
#print axioms Memory.memberActions_last
#print axioms Memory.newException_fresh
#print axioms Memory.baseCast_null
#print axioms Memory.baseCast_shared

namespace MemoryTests

def base : Memory := {}

def expect [BEq α] (v : α) (r : Except Fault α) : Bool := r.toOption == some v

def ub (r : Except Fault α) : Bool :=
  match r with
  | .error (.ub _) => true
  | _ => false

def unsupported (r : Except Fault α) : Bool :=
  match r with
  | .error (.unsupported _) => true
  | _ => false

def bump (ref : Bool) : Except Fault Value := do
  let m ← base.bind "x" false (.num 40)
  let x ← m.lookup "x"
  let arg ← if ref then pure x else m.load x
  let m ← m.enter.bind "param" ref arg
  let p ← m.lookup "param"
  let m ← m.write p (.num 41)
  let .num y ← m.load p | throw (.unsupported "expected scalar")
  let .num z ← m.leave.load x | throw (.unsupported "expected scalar")
  return .num (y + z)

#guard expect (.num 82) (bump true)
#guard expect (.num 81) (bump false)
#guard expect (.num 1) (do
  let m ← base.bind "x" false (.num 1)
  let m ← m.enter.bind "x" false (.num 2)
  m.leave.load (← m.leave.lookup "x"))

#guard ub (do
  let m ← base.enter.bind "x" false (.num 1)
  let p ← m.address (← m.lookup "x")
  let m ← m.leave.bind "x" false (.num 2)
  m.deref p)

def allocated (op : Memory → Value → Except Fault α) : Except Fault α := do
  let (m, p) ← base.alloc true 4 [.num 3, .num 5] (.num 0) (some .int)
  op m p

#guard expect (.num 5) (allocated fun m p => do m.load (← m.deref (← m.offset p 1)))
#guard expect (.num 0) (allocated fun m p => do m.load (← m.deref (← m.offset p 2)))
#guard expect (-4) (allocated fun m p => do m.diff p (← m.offset p 4))
#guard ub (allocated fun m p => do m.deref (← m.offset p 4))
#guard ub (allocated fun m p => m.offset p 5)
#guard ub (allocated fun m p => m.offset p (-1))
#guard ub (allocated fun m p => do
  let (m, q) ← m.alloc false 1 []
  m.diff p q)
#guard ub (allocated fun m p => m.free false p)
#guard ub (allocated fun m p => do m.free true (← m.offset p 1))
#guard ub (allocated fun m p => do (← m.free true p).free true p)
#guard ub (allocated fun m p => do (← m.free true p).deref p)
#guard ub (do
  let m ← base.array "a" 2 []
  m.free true (← m.address (← m.lookup "a")))
#guard ub (do
  let (m, p) ← base.alloc true 1000000000 [] .uninit
  m.load (← m.deref (← m.offset p 999999999)))
#guard expect (.num 7) (do
  let (m, p) ← base.enter.alloc false 1 [.num 7]
  m.leave.load (← m.leave.deref p))
#guard expect true (do
  let (m, p) ← base.alloc true 0 []
  let m ← m.free true p
  let _ ← m.free false (.ptr .null)
  return true)
#guard expect (.ptr .null) (base.offset (.ptr .null) 0)
#guard expect 0 (base.diff (.ptr .null) (.ptr .null))
#guard ub (base.offset (.ptr .null) 1)
#guard ub (base.deref (.ptr .null))
#guard expect true (allocated fun m p => do
  let q ← m.offset p 4
  return (← m.toPointer (← m.toInteger q) (some .int)) == q)
#guard unsupported (allocated fun m p => do m.toPointer (← m.toInteger p) (some .bool))
#guard unsupported (base.toPointer (.num 17))
#guard unsupported (base.alloc true (2^32) [])

def linked : Param := ⟨"link", .int, true⟩
def owned : Param := ⟨"own", .int, false⟩

def fixture (op : Memory → Value → Value → Except Fault α) : Except Fault α := do
  let m ← base.bind "x" false (.num 7)
  let x ← m.lookup "x"
  let (m, o) ← m.enter.record [linked, owned]
  let m ← m.initField o linked x
  let m ← m.initField o owned (.num 9)
  op m o x

#guard expect true (fixture fun m o x => do
  let (m, copy) ← m.record [linked, owned]
  let m ← m.copyRecord [linked, owned] copy o
  let m ← m.write (← m.member copy "own") (.num 8)
  let m ← m.write (← m.member copy "link") (.num 4)
  return (← m.load x) == .num 4 && (← m.load (← m.member o "own")) == .num 9)
#guard ub (fixture fun m o _ => do
  let f ← m.member o "own"
  (m.endRecord o).load f)
#guard expect (.num 7) (fixture fun m o x => (m.endRecord o).leave.load x)
#guard ub (do
  let (m, o) ← base.record [linked]
  m.member o "link")
#guard expect true (fixture fun m o _ => do
  let (m, b) ← (m.onExit "first" o).record []
  let m := m.onExit "second" b
  return m.actions == [("second", b), ("first", o)])
#guard expect true (fixture fun m o _ => do
  let f ← m.member o "own"
  let m ← (m.onExit "last" o).promote f
  return m.actions.isEmpty && m.leave.actions == [("last", o)] && (← m.leave.load f) == .num 9)
#guard expect (.num 2) (do
  let (m, v) ← base.enter.materialize .int (.num 2)
  (← m.promote v).leave.load v)
#guard ub (do
  let (m, v) ← base.enter.materialize .int (.num 2)
  m.leave.load v)

-- [stmt.jump]/2. A later scalar must expire before an older destructor runs.
#guard expect true (do
  let (m, o) ← base.record []
  let m ← (m.onExit "older" o).bind "x" false (.num 1)
  let x ← m.lookup "x"
  return m.actions == [("", x), ("older", o)])

def addresses (a b : Addr) : Except Fault Bool := do
  let m ← base.bind "x" false (.num 1)
  let m ← m.array "array" 3 []
  let (m, _) ← m.record [owned]
  -- Blocks 1, 2, 3, 4 are respectively the scalar, array, record and its member.
  return m.unspecifiedEq a b

#guard expect true (addresses ⟨1, 0⟩ ⟨2, 3⟩)
#guard expect true (addresses ⟨1, 1⟩ ⟨2, 0⟩)
#guard expect false (addresses ⟨1, 1⟩ ⟨2, 1⟩)
#guard expect false (addresses ⟨2, 0⟩ ⟨2, 3⟩)
#guard expect false (addresses ⟨4, 0⟩ ⟨2, 3⟩)
#guard expect false (addresses ⟨1, 1⟩ .null)

def heapRecord (op : Memory → Value → Value → Value → Except Fault α) : Except Fault α :=
  fixture fun m obj x => do
    let (m, ptr) ← (m.onExit "dtor" obj).toHeap obj
    op m ptr obj x

#guard expect true (heapRecord fun m _ _ _ => pure m.actions.isEmpty)
#guard expect true (heapRecord fun m p obj _ => do
  return (← m.leave.deleting p) == some ("dtor", obj))
#guard expect (.num 9) (heapRecord fun m p _ _ => do
  let m := m.leave
  m.load (← m.member (← m.deref p) "own"))
#guard expect (.num 8) (heapRecord fun m p _ x => do
  let m := m.leave
  let some (_, o) ← m.deleting p | throw (.unsupported "missing destructor")
  let m ← m.write (← m.member o "link") (.num 8)
  (m.endRecord o).load x)
#guard ub (heapRecord fun m p obj _ => (m.endRecord obj).deleting p)
#guard ub (heapRecord fun m p _ _ => m.free true p)
#guard ub (heapRecord fun m p _ _ => do m.deleting (← m.offset p 1))
#guard ub (fixture fun m obj _ => do m.deleting (← m.address obj))
#guard unsupported (heapRecord fun m p _ _ => m.free false p)
#guard expect true (do
  let (m, obj) ← base.record []
  let (m, p) ← (m.onExit "" obj).toHeap obj
  return (← m.deleting p) == some ("", obj))
#guard expect true (do
  let (m, p) ← base.alloc false 1 []
  return (← m.deleting p).isNone && (← m.deleting (.ptr .null)).isNone)

end MemoryTests

namespace MemoryTests

/-- Equal represented addresses do not merge object identities. -/
private def neighbors (check : Memory → Addr → Addr → Except Fault α) : Except Fault α := do
  let (m, obj) ← base.record [⟨"a", .int, false⟩, ⟨"b", .int, false⟩]
  let .loc a ← m.member obj "a" | throw (.unsupported "missing a")
  let .loc b ← m.member obj "b" | throw (.unsupported "missing b")
  check m { a with index := 1 } b

#guard expect (some (4, 4)) (neighbors fun m a b => pure (m.relative a b))
#guard ub (neighbors fun m a _ => m.deref (.ptr a))
#guard ub (neighbors fun m a b => m.diff (.ptr a) (.ptr b))
#guard ub (heapRecord fun m p obj _ => do (← m.beginDestruction obj).deleting p)
#guard expect (.num 9) (heapRecord fun m _ obj _ => do
  let m ← m.beginDestruction obj
  m.load (← m.member obj "own"))

end MemoryTests

namespace MemoryTests

private def leafTy := Ty.record "Leaf"
private def leaf : Record := { name := "Leaf", fields := [linked, owned], dtor := some "Leaf.dtor" }
private def child : Param := ⟨"child", leafTy, false⟩
private def middle : Record := { name := "Middle", fields := [child, owned] }
private def grandchild : Param := ⟨"mid", .record "Middle", false⟩
private def second : Param := ⟨"other", leafTy, false⟩
private def classes := [leaf, middle]

private def slot (m : Memory) (parent : Value) (field : Param) : Except Fault Addr := do
  let .loc a ← m.member parent field.id | throw (.unsupported "expected field slot")
  return a

private def buildLeaf (m : Memory) (x : Value) (a : Addr) : Except Fault (Memory × Value) := do
  let (m, o) ← m.record leaf.fields (some leafTy) classes (slot := some a)
  let m ← m.initField o linked x
  let m ← m.initField o owned (.num 19)
  return (m.onExit "Leaf.dtor" o, o)

/-- Complete one nested member, leaving the second unconstructed. -/
private def nested (op : Memory → Value → Value → Value → Except Fault α) : Except Fault α := do
  let m ← base.bind "external" false (.num 3)
  let x ← m.lookup "external"
  let (m, parent) ← m.enter.record [child, owned, second] (some (.record "Parent")) classes
  let (m, sub) ← buildLeaf m.enter x (← slot m parent child)
  let m ← m.initField parent child sub
  op m.leave parent sub x

#guard expect true (nested fun m p sub _ => do
  return (← m.member p child.id) == sub && m.actions.isEmpty)
#guard expect (.num 19) (nested fun m p _ _ => do
  m.load (← m.member (← m.member p child.id) owned.id))
#guard expect true (nested fun m p sub x => do
  let m ← m.defaultMember (← slot m p owned) owned.ty
  let (m, other) ← buildLeaf m x (← slot m p second)
  let m ← m.initField p second other
  let scalar ← m.member p owned.id
  return m.memberActions p == [("Leaf.dtor", other), ("", scalar), ("Leaf.dtor", sub)])
#guard expect true (nested fun m p sub _ => do
  let m ← m.defaultMember (← slot m p owned) owned.ty
  let scalar ← m.member p owned.id
  return m.memberActions p == [("", scalar), ("Leaf.dtor", sub)])
#guard ub (nested fun m p _ _ => do m.member (← m.member p second.id) owned.id)
#guard expect true (nested fun m p _ _ => do
  let a ← slot m p second
  return m.phaseAt a.block == some .reserved && (← m.address (.loc a)) == .ptr a)
#guard ub (nested fun m p sub _ => do
  let loc ← m.member sub owned.id
  (m.endRecord p).load loc)
#guard expect (.num 3) (nested fun m p _ x => (m.endRecord p).load x)
#guard unsupported (nested fun m p sub _ => m.initField p child sub)
#guard ub (nested fun m _ sub _ => do m.deleting (← m.address sub))
#guard expect true (nested fun m p sub _ => do
  let m ← m.initField p owned (.num 5)
  let m ← (m.onExit "Parent.dtor" p).promote (← m.member sub owned.id)
  return (← m.leave.load (← m.leave.member p owned.id)) == .num 5 &&
    m.leave.actions == [("Parent.dtor", p)])
#guard expect true (nested fun m _ sub x => do
  let ref : Param := ⟨"alias", leafTy, true⟩
  let (m, alias) ← m.record [ref]
  let m ← m.initField alias ref sub
  return m.memberActions alias == [] && (← (m.endRecord alias).member sub linked.id) == x)
#guard expect true (nested fun m p sub _ => do
  let .loc a ← m.member sub owned.id | throw (.unsupported "missing leaf")
  let .loc b ← m.member p owned.id | throw (.unsupported "missing sibling")
  return m.relative a b == some (8,16))
#guard expect true (do
  let m ← base.bind "x" false (.num 1)
  let x ← m.lookup "x"
  let (m, root) ← m.enter.record [grandchild] (some (.record "Root")) classes
  let (m, mid) ← m.enter.record middle.fields (some (.record "Middle")) classes
    (slot := some (← slot m root grandchild))
  let (m, sub) ← buildLeaf m.enter x (← slot m mid child)
  let m ← m.initField mid child sub
  let m ← (m.leave.onExit "" mid).initField root grandchild mid
  let loc ← m.member sub owned.id
  let m ← (m.leave.onExit "Root.dtor" root).promote loc
  return (← m.leave.load loc) == .num 19 && ub ((m.leave.endRecord root).load loc))

end MemoryTests

namespace MemoryTests

private def startElement (m : Memory) (arr : Value) (n : Int) : Except Fault (Memory × Value) := do
  let (m, obj) ← m.record [owned] (some leafTy) classes (some arr)
  let m ← m.initField obj owned (.num n)
  return (m, obj)

private def attach (m : Memory) (arr : Value) (n : Int) : Except Fault (Memory × Value) := do
  let (m, obj) ← startElement m arr n
  return (← (m.onExit "Leaf.dtor" obj).attachElement arr obj, obj)

-- A complete first element needs its referent, even if a later
-- initializer throws. A pending referent has no completed element yet.
private def rollbackOrder (dynamic marked : Bool) : Except Fault Bool := do
  let (m, older) ← base.enter.record []
  let (m, arr) ← (m.onExit "older" older).reserveArray leafTy 3 dynamic
  let (m, ref) ← m.record []
  let m := m.onExit "ref" ref
  let m ← if marked then m.markExtension ref else pure m
  let (m, arg) ← m.record []
  let m := m.onExit "arg" arg
  let before := [("arg", arg), ("ref", ref), ("", arr), ("older", older)]
  unless m.actions == before do return false
  let (m, first) ← attach m arr 1
  let order := if marked && !dynamic then
    [("arg", arg), ("", arr), ("ref", ref), ("older", older)] else before
  unless m.actions == order && m.memberActions arr == [("Leaf.dtor", first)] do return false
  let (m, pending) ← m.record []
  let m ← (m.onExit "pending" pending).markExtension pending
  unless m.actions == ("pending", pending) :: order do return false
  let (m, second) ← attach m arr 2
  let next := if dynamic then ("pending", pending) :: before else
    if marked then [("arg", arg), ("", arr), ("pending", pending), ("ref", ref), ("older", older)]
    else [("arg", arg), ("ref", ref), ("", arr), ("pending", pending), ("older", older)]
  return m.actions == next && m.memberActions arr == [("Leaf.dtor", second), ("Leaf.dtor", first)]

#guard expect true (rollbackOrder false false)
#guard expect true (rollbackOrder false true)
#guard expect true (rollbackOrder true false)
#guard expect true (rollbackOrder true true)
#guard orderGuard (· == 3) (· == 1) [1, 2, 3, 1, 3] == [2, 3, 1, 1, 3]
#guard orderGuard (· == 3) (· == 1) [1, 2, 1] == [1, 2, 1]

-- Storage-only marks and objects with destructors share one ordering.
-- The pending argument is unmarked. Only the array and the marked
-- class have explicit actions. The scalar still has to outlive the array.
#guard expect true (do
  let (m, .loc root) ← base.enter.reserveArray leafTy 2 false
    | throw (.unsupported "missing array")
  let (m, .loc ref) ← m.record [] | throw (.unsupported "missing referent")
  let m ← (m.onExit "ref" (.loc ref)).markExtension (.loc ref)
  let (m, .loc cell) ← m.materialize .int (.num 42) | throw (.unsupported "missing cell")
  let (m, .loc arg) ← (← m.markExtension (.loc cell)).materialize .int (.num 0)
    | throw (.unsupported "missing argument")
  let (m, _) ← attach m (.loc root) 1
  let s :: _ := m.scopes | return false
  return s.owned == [arg.block, root.block, cell.block, ref.block] &&
    s.exits == [("", .loc root), ("ref", .loc ref)] &&
    m.actions == [("", .loc arg), ("", .loc root), ("", .loc cell), ("ref", .loc ref)])

private def recordArray (dynamic : Bool)
    (op : Memory → Value → Value → Value → Value → Except Fault α) : Except Fault α := do
  let (m, arr) ← base.enter.reserveArray leafTy 2 dynamic
  let (m, a) ← attach m arr 1
  let (m, b) ← attach m arr 2
  let (m, result) ← m.finishArray arr
  op m arr a b result

#guard expect true (recordArray false fun m arr a b result => do
  return result == arr && m.actions == [("", arr)] &&
    m.memberActions arr == [("Leaf.dtor", b), ("Leaf.dtor", a)])
#guard expect true (recordArray false fun m _ a b loc => do
  let p ← m.address loc
  return (← m.deref p) == a && (← m.deref (← m.offset p 1)) == b)
#guard expect 1 (recordArray false fun m _ a b _ => do
  m.diff (← m.address b) (← m.address a))
#guard expect (.num 2) (recordArray true fun m _ _ _ p => do
  let m := m.leave
  let second ← m.deref (← m.offset p 1)
  m.load (← m.member second owned.id))
#guard expect true (recordArray true fun m arr _ _ p => do
  return m.actions.isEmpty && (← m.leave.deletingArray p) == some arr)
#guard ub (recordArray true fun m _ _ _ p => m.deleting p)
#guard ub (recordArray false fun m _ a _ _ => do m.deletingArray (← m.address a))
#guard ub (recordArray true fun m _ _ _ p => do m.deletingArray (← m.offset p 1))
#guard ub (recordArray true fun m arr _ _ p => (m.endRecord arr).deletingArray p)
#guard ub (recordArray true fun m arr _ _ p => do (← m.beginDestruction arr).deletingArray p)
#guard ub (recordArray true fun m _ _ _ p => do m.deref (← m.offset p 2))
#guard ub (recordArray false fun m _ _ b _ => do
  let p ← m.address b
  (m.endRecord b).deref p)
#guard expect true (recordArray false fun m arr _ b _ => do
  let m ← m.promote (← m.member b owned.id)
  return m.actions.isEmpty && m.leave.actions == [("", arr)])
#guard expect true (do
  let (m, arr) ← base.reserveArray leafTy 2 false
  let (m, a) ← startElement m arr 1
  let self ← m.address a
  let next ← m.offset self 1
  let tok ← m.toInteger self
  let m ← (m.onExit "A" a).attachElement arr a
  let (m, b) ← attach m arr 2
  return (← m.toPointer tok (some leafTy)) == self && (← m.deref next) == b)
#guard expect true (do
  let (m, arr) ← base.reserveArray leafTy 1000000000 true
  let (m, a) ← attach m arr 1
  let (m, b) ← startElement m arr 2
  let m := m.endRecord b
  return m.memberActions arr == [("Leaf.dtor", a)] && m.actions == [("", arr)] &&
    unsupported (m.finishArray arr))
#guard expect true (do
  let (m, arr) ← base.reserveArray leafTy 0 true
  let (m, p) ← m.finishArray arr
  return ub (m.deref p) && (← m.deletingArray p) == some arr && m.memberActions arr == [])
#guard unsupported (do
  let (m, arr) ← base.reserveArray leafTy 1 false
  let (m, obj) ← startElement m arr 1
  m.attachElement arr obj)
#guard expect true (nested fun m p _ _ => do
  let m := (m.onExit "Owner" p).endRecord p
  return m.actions.isEmpty && m.memberActions p == [] && (m.leave.actions.isEmpty))

private def exceptionTest (catchRef : Bool) : Except Fault Value := do
  let m ← base.enter.bind "source" false (.num 5)
  let (m, e) ← m.newException .int (← m.load (← m.lookup "source"))
  let m := m.leave
  let arg ← if catchRef then pure e else m.load e
  let m ← m.enter.bind "handler" catchRef arg
  let m ← m.write (← m.lookup "handler") (.num 9)
  -- A rethrow in this handler keeps the original exception alive.
  m.leave.load e

#guard expect (.num 9) (exceptionTest true)
#guard expect (.num 5) (exceptionTest false)
#guard ub (do
  let (m, ex) ← base.newException .int (.num 9)
  (m.endException ex).load ex)
#guard ub (do
  let (m, ex) ← base.newException .int (.num 9)
  m.free false (← m.address ex))
#guard expect (.num 1) (do
  let (m, first) ← base.newException .int (.num 1)
  let (m, second) ← m.newException .uint (.num 2)
  (m.endException second).load first)
#guard unsupported (base.newException leafTy (.num 1))

end MemoryTests

namespace MemoryTests

private def edge (name : String) (shared : Bool := false) : Param :=
  ⟨(if shared then "virtual:" else "base:") ++ name, .record name, false⟩

private def makeBase (m : Memory) (parent : Value) (owner : Record)
    (records : List Record) (shared : Bool := false) : Except Fault (Memory × Value) := do
  let a ← slot m parent (edge owner.name shared)
  m.record owner.fields (some (.record owner.name)) records none (some parent) (slot := some a)

private def attachBase (m : Memory) (parent : Value) (owner : Record)
    (records : List Record) (shared : Bool := false) : Except Fault (Memory × Value) := do
  let (m, subobject) ← makeBase m parent owner records shared
  let m ← m.defaultMember (← slot m subobject owned) owned.ty
  let m := m.onExit owner.name subobject
  return (← m.initField parent (edge owner.name shared) subobject, subobject)

private def diamond (leftVirtual rightVirtual : Bool)
    (op : Memory → Value → Value → Value → Except Fault α) : Except Fault α := do
  let a : Record := { name := "A", fields := [owned] }
  let b : Record := { name := "B", fields := [edge "A" leftVirtual] }
  let c : Record := { name := "C", fields := [edge "A" rightVirtual] }
  let virtuals := if leftVirtual || rightVirtual then [edge "A" true] else []
  let classes := [a, b, c]
  let (m, top) ← base.record (virtuals ++ [edge "B", edge "C"]) (some (.record "D")) classes
  let m ← if virtuals.isEmpty then pure m else do
    let (m, _) ← attachBase m top a classes true
    pure m
  let (m, left) ← makeBase m top b classes
  let m ← if leftVirtual then pure m else do
    let (m, _) ← attachBase m left a classes
    pure m
  let m ← (m.onExit "B" left).initField top (edge "B") left
  let (m, right) ← makeBase m top c classes
  let m ← if rightVirtual then pure m else do
    let (m, _) ← attachBase m right a classes
    pure m
  let m ← (m.onExit "C" right).initField top (edge "C") right
  op m top left right

#guard expect true (diamond false false fun m d b c => do
  let l ← m.baseCast [("B", false), ("A", false)] d
  let r ← m.baseCast [("C", false), ("A", false)] d
  return l != r && l == (← m.baseCast [("A", false)] b) && r == (← m.baseCast [("A", false)] c))
#guard expect true (diamond false false fun m d b _ => do
  let l ← m.baseCast [("A", false)] b
  return (← m.isBaseSubobject l) && !(← m.isBaseSubobject d) &&
    (← m.recordName l) == "A" && (← m.mostDerived l) == d)
#guard expect true (diamond false false fun m d b c => do
  let p ← m.address d
  return (← m.baseCast [("B", false)] p) == (← m.address b) &&
    (← m.baseCast [("C", false)] p) == (← m.address c))
#guard expect true (diamond true true fun m d b c => do
  let a ← m.baseCast [("A", true)] d
  return (← m.baseCast [("A", true)] b) == a && (← m.baseCast [("A", true)] c) == a)
#guard expect true (diamond true true fun m d b c => do
  let a ← m.baseCast [("A", true)] d
  return m.memberActions b == [] && m.memberActions c == [] &&
    m.memberActions d == [("C", c), ("B", b), ("A", a)])
#guard expect true (diamond true false fun m d b c => do
  let a ← m.baseCast [("A", true)] d
  return (← m.baseCast [("A", true)] b) == a && (← m.baseCast [("A", false)] c) != a)
#guard expect (.num 5) (diamond true true fun m _ b c => do
  let l ← m.baseCast [("A", true)] b
  let r ← m.baseCast [("A", true)] c
  let m ← m.write (← m.member l owned.id) (.num 5)
  m.load (← m.member r owned.id))
#guard expect true (diamond false false fun m _ b c => do
  let .loc x ← m.baseCast [("A", false)] b | throw (.unsupported "expected B::A")
  let .loc y ← m.baseCast [("A", false)] c | throw (.unsupported "expected C::A")
  return (m.relative x y).isNone && m.uncertainBaseLayout {x with index := 1} y)
#guard ub (diamond true true fun m d b _ => do
  let p ← m.baseCast [("A", true)] (← m.address b)
  (m.endRecord d).deref p)
#guard expect (.ptr .null) (base.baseCast [("A", true)] (.ptr .null))
#guard expect true (do
  let (m, outer) ← base.record [child] (some (.record "Outer")) classes
  let m ← m.bind "x" false (.num 1)
  let (m, inner) ← buildLeaf m (← m.lookup "x") (← slot m outer child)
  let m ← m.initField outer child inner
  return (← m.mostDerived inner) == inner && !(← m.isBaseSubobject inner))
#guard ub (do
  let (m, d) ← base.record [edge "Leaf"] (some (.record "D")) classes
  m.member (← m.baseCast [("Leaf", false)] d) owned.id)
#guard expect true (do
  let (m, d) ← base.record [edge "Leaf"] (some (.record "D")) classes
  let before ← m.baseCast [("Leaf", false)] (← m.address d)
  let (m, b) ← attachBase m d leaf classes
  return before == (← m.address b) && (← m.deref before) == b)
#guard expect true (do
  let (m, d) ← base.record [edge "Leaf" true] (some (.record "D")) classes
  let .loc a ← m.baseCast [("Leaf", true)] d | throw (.unsupported "expected a base")
  return m.phaseAt a.block == some .reserved && m.memberActions d == [] &&
    (m.endRecord d).phaseAt a.block == some .ended)
#guard ub (do
  let (m, d) ← base.record [edge "Leaf"] (some (.record "D")) classes
  m.checkCall d)

end MemoryTests

namespace MemoryTests

#print axioms Memory.memberArray_cleanup
#print axioms Memory.finishMemberArray

private def numbers : Param := ⟨"nums", .array .int 3, false⟩
private def children : Param := ⟨"items", .array leafTy 2, false⟩

private def scalarMember (check : Memory → Value → Addr → Except Fault α) : Except Fault α := do
  let (m, owner) ← base.enter.record [numbers, owned]
  let a ← m.arrayMember owner numbers
  check m owner a

#guard ub (scalarMember fun m _ a => m.load (.loc a))
#guard ub (scalarMember fun m _ a => m.deref (.ptr {a with index := 3}))
#guard expect true (scalarMember fun m owner a => do
  let .loc b ← m.member owner owned.id | throw (.unsupported "missing sibling")
  let stop := { a with index := 3 }
  return m.relative stop b == some (12,12) && ub (m.diff (.ptr stop) (.ptr b)))
#guard expect true (scalarMember fun m owner a => do
  let m ← m.defaultMember a numbers.ty
  let m ← m.write (.loc a) (.num 42)
  let last := {a with index := 2}
  let m ← m.write (.loc last) (.num 5)
  let m ← m.fillScalarTail a 1 (.num 0)
  return (← m.load (.loc a)) == .num 42 && (← m.load (.loc last)) == .num 0 &&
    ub ((m.endRecord owner).deref (.ptr last)))
#guard unsupported (scalarMember fun m _ a => m.fillScalarTail a 4 (.num 0))
#guard unsupported (scalarMember fun m owner _ =>
  m.arrayMember owner {numbers with ty := .array .int 4})
#guard unsupported (base.record [⟨"bad", .array .int 0, false⟩])
#guard expect (.num 0) (do
  let big : Param := ⟨"big", .array .int 1000000000, false⟩
  let (m, obj) ← base.record [big]
  let a ← m.arrayMember obj big
  let m ← m.fillScalarTail a 0 (.num 0)
  m.load (.loc {a with index := 999999999}))

private def memberPrefix (check : Memory → Value → Value → Value → Except Fault α) :
    Except Fault α := do
  let (m, parent) ← base.enter.record [owned, children, second] (some (.record "P")) classes
  let m ← m.defaultMember (← slot m parent owned) owned.ty
  let arr := Value.loc (← m.arrayMember parent children)
  let (m, a) ← attach m.enter arr 17
  check m parent arr a

#guard expect true (memberPrefix fun m parent arr a => do
  let (m, b) ← startElement m arr 18
  let self ← m.address b
  let m := m.endRecord b
  let sibling ← m.member parent owned.id
  return m.actions.isEmpty && m.memberActions parent == [("", arr), ("", sibling)] &&
    m.memberActions arr == [("Leaf.dtor", a)] && ub (m.deref self) &&
    unsupported (m.finishArray arr))
#guard expect true (memberPrefix fun m parent arr a => do
  let (m, b) ← attach m arr 18
  let (m, same) ← m.finishArray arr
  let p ← m.address a
  let q ← m.address b
  let m := m.leave
  return same == arr && (← m.member parent children.id) == arr && m.actions.isEmpty &&
    (← m.diff q p) == 1 && (← m.deref q) == b &&
    m.memberActions arr == [("Leaf.dtor", b), ("Leaf.dtor", a)] &&
    ub (m.deletingArray p) && ub ((m.endRecord parent).deref q))
#guard expect true (memberPrefix fun m parent arr _ => do
  let (m, b) ← attach m arr 18
  let (m, _) ← m.finishArray arr
  let n ← m.member b owned.id
  let m ← (m.leave.onExit "P.dtor" parent).promote n
  return m.actions.isEmpty && m.leave.actions == [("P.dtor", parent)] &&
    (← m.leave.load n) == .num 18)
#guard unsupported (memberPrefix fun m _ arr _ => m.finishArray arr)
#guard ub (memberPrefix fun m _ arr _ => do
  m.deref (← m.offset (← m.address arr) 1))

end MemoryTests

namespace MemoryTests

private def zeroOwner (pre : Bool)
    (check : Memory → Value → Except Fault α) : Except Fault α := do
  let fields := [owned, linked, numbers, children, ⟨"p", .ptr .int, false⟩,
    ⟨"single", .float32, false⟩, ⟨"double", .float64, false⟩]
  let (m, obj) ← base.record fields (some (.record "O")) classes none none pre
  let m ← fields.foldlM (fun mem f => do
    if f.isRef || f.id == children.id then return mem
    mem.defaultMember (← slot mem obj f) f.ty) m
  check m obj

#guard expect true (zeroOwner true fun m obj => m.preZeroed obj)
#guard expect false (zeroOwner false fun m obj => m.preZeroed obj)
#guard expect (.num 0) (zeroOwner true fun m obj => do m.load (← m.member obj owned.id))
#guard ub (zeroOwner false fun m obj => do m.load (← m.member obj owned.id))
#guard ub (zeroOwner true fun m obj => m.member obj linked.id)
#guard expect (.ptr .null) (zeroOwner true fun m obj => do m.load (← m.member obj "p"))
#guard expect (.fp .binary32 0) (zeroOwner true fun m obj => do m.load (← m.member obj "single"))
#guard expect (.fp .binary64 0) (zeroOwner true fun m obj => do m.load (← m.member obj "double"))
#guard expect (.num 0) (zeroOwner true fun m obj => do
  let a ← m.arrayMember obj numbers
  m.load (.loc {a with index := 2}))
#guard expect true (zeroOwner true fun m obj => do
  let arr ← m.member obj children.id
  return (← m.preZeroed arr) && m.memberActions arr == [] && ub (m.deref (← m.address arr)))
#guard expect false (zeroOwner false fun m obj => do
  m.preZeroed (← m.member obj children.id))

end MemoryTests

namespace MemoryTests

#print axioms Memory.row_cleanup

private def grid : Param := ⟨"a", .array (.array .int 3) 2, false⟩

private def matrix (check : Memory → Value → Addr → Addr → Addr → Except Fault α) :
    Except Fault α := do
  let (m, obj) ← base.enter.record [grid, owned]
  let a ← m.arrayMember obj grid
  let (m, x, _) ← m.addRow a 0
  let (m, y, _) ← m.addRow a 1
  check m obj a x y

#guard unsupported (base.record [⟨"a", .array (.array .int 0) 2, false⟩])
#guard unsupported (matrix fun m _ a _ _ => m.addRow a 2)
#guard unsupported (matrix fun m _ a _ _ => m.addRow a 0)
#guard ub (matrix fun m _ a _ _ => m.rowAt a 2)
#guard ub (matrix fun m _ _ x _ => m.load (.loc x))
#guard expect true (matrix fun m _ a x y => do
  let (b, t, n) ← m.rowAt a 1
  return (← m.deref (.ptr a)) == .loc x && b == y && t == .int && n == 3)
#guard expect true (matrix fun m _ a _ y => do
  let (m, p) ← m.arrayAddress (.loc y) .int 3
  return (← m.diff p (.ptr a)) == 1 && (← m.deref p) == .loc y &&
    (← m.address (.loc y)) == .ptr y)
#guard expect true (matrix fun m _ _ x y => do
  let stop := {x with index := 3}
  return m.relative stop y == some (12,12) && ub (m.deref (.ptr stop)) &&
    ub (m.diff (.ptr y) (.ptr stop)))
#guard expect true (matrix fun m obj a x y => do
  let .loc sibling ← m.member obj owned.id | throw (.unsupported "missing sibling")
  let (m, whole) ← m.arrayAddress (.loc a) (.array .int 3) 2
  let (m, again) ← m.arrayAddress (.loc a) (.array .int 3) 2
  let .ptr stop ← m.offset whole 1 | throw (.unsupported "missing whole-array end")
  return (← m.deref whole) == .loc a && whole == again &&
    m.relative stop sibling == some (24,24) && ub (m.deref (.ptr stop)) &&
    ub (m.offset whole 2) && ub (m.leave.deref whole) &&
    ub (m.leave.deref (.ptr x)) && ub (m.leave.deref (.ptr y)))
#guard expect true (matrix fun m _ a _ _ => do
  let token ← m.toInteger (.ptr {a with index := 1})
  return (← m.toPointer token (some (.array .int 3))) == .ptr {a with index := 1} &&
    unsupported (m.toPointer token (some (.array .int 4))))
#guard expect true (do
  let field : Param := ⟨"a", .array (.array leafTy 2) 3, false⟩
  let (m, obj) ← base.enter.record [field] (some (.record "O")) classes none none true
  let a ← m.arrayMember obj field
  let (m, x, _) ← m.addRow a 0
  let (m, y, _) ← m.addRow a 1
  let (m, z, _) ← m.addRow a 2
  let (m, first) ← attach m (.loc x) 1
  let (m, second) ← attach m (.loc x) 2
  let (m, _) ← m.finishArray (.loc x)
  let (m, third) ← attach m (.loc y) 3
  let (m, pending) ← startElement m (.loc y) 4
  let m := m.endRecord pending
  return (← m.preZeroed (.loc y)) && m.memberActions (.loc a) ==
    [("", .loc z), ("", .loc y), ("", .loc x)] && m.memberActions (.loc z) == [] &&
    m.memberActions (.loc y) == [("Leaf.dtor", third)] &&
    m.memberActions (.loc x) == [("Leaf.dtor", second), ("Leaf.dtor", first)] &&
    ub ((m.endRecord obj).deref (.ptr y)))

end MemoryTests

namespace MemoryTests

private def rows (heap : Bool) (check : Memory → Value → Value → Addr → Addr → Except Fault α) :
    Except Fault α := do
  let (m, arr) ← base.enter.reserveArray (.array .int 3) 2 heap
  let .loc a := arr | throw (.unsupported "expected outer array")
  let (m, x, _) ← m.addRow a 0
  let (m, y, _) ← m.addRow a 1
  let (m, result) ← m.finishArray arr
  check m arr result x y

#guard expect true (rows false fun m arr result x y => do
  return result == arr && m.actions == [("", arr)] && ub (m.leave.deref (.ptr x)) &&
    ub (m.leave.deref (.ptr y)))
#guard expect true (rows true fun m arr result x y => do
  let m := m.leave
  let .ptr a := result | throw (.unsupported "expected dynamic storage")
  return m.actions == [] && (← m.deref result) == .loc x &&
    (← m.deref (← m.offset result 1)) == .loc y && (← m.deletingArray result) == some arr &&
    ub (m.deletingArray (.ptr x)) && ub (m.deletingArray (.ptr {a with index := 1})) &&
    ub ((m.endRecord arr).deref result) && ub ((m.endRecord arr).deref (.ptr x)))
#guard expect true (do
  let (m, arr) ← base.reserveArray (.array .int 3) 0 true
  let (m, ptr) ← m.finishArray arr
  return ub (m.deref ptr) && (← m.deletingArray ptr) == some arr)
#guard expect true (do
  let (m, arr) ← base.reserveArray (.array .int 3) 250000 true
  return m.blocks.size == 2 && m.actions == [("", arr)] && unsupported (m.finishArray arr))
#guard expect true (do
  let (m, arr) ← base.enter.materialize (.array .int 3) (.list [.num 7, .num 42])
  let item ← m.deref (← m.offset (← m.address arr) 1)
  let m ← m.promote item
  let m := m.leave
  let tail ← m.deref (← m.offset (← m.address arr) 2)
  return (← m.load item) == .num 42 && (← m.load tail) == .num 0 && ub (m.leave.load item))
#guard unsupported (base.materialize (.array .int 1) (.list [.num 1,.num 2]))
#guard unsupported (base.materialize (.array leafTy 1) (.list []))

private def pendingScalars (check : Memory → Addr → Except Fault α) : Except Fault α := do
  let m ← base.array "v" 3 [] .uninit (some .int)
  let .loc a ← m.lookup "v" | throw (.unsupported "missing local")
  check (← m.beginArray a (.array .int 3)) a

#guard ub (pendingScalars fun m a => m.load (.loc a))
#guard ub (pendingScalars fun m a => m.write (.loc a) (.num 42))
#guard unsupported (pendingScalars fun m a => m.initItem {a with index := 1} (.num 42))
#guard unsupported (pendingScalars fun m a => m.fillScalarTail a 1 (.num 0))
#guard expect true (pendingScalars fun m a => do
  let second := {a with index := 1}
  let third := {a with index := 2}
  let first ← m.initItem a (.num 7)
  unless unsupported (first.initItem a (.num 99)) && unsupported (first.initItem third (.num 99))
    do return false
  let changed ← first.write (.loc a) (.num 40)
  let next ← changed.initItem second (.num 2)
  return (← next.load (.loc a)) == .num 40 && (← next.load (.loc second)) == .num 2 &&
    ub (next.load (.loc third)) && ub (next.write (.loc third) (.num 1)) &&
    unsupported (next.initItem second (.num 3)))
#guard expect true (pendingScalars fun m a => do
  let first ← m.initItem a .uninit
  let next ← first.initItem {a with index := 1} (.num 42)
  let .error (.ub "read of indeterminate value") := next.load (.loc a) | return false
  return (← next.load (.loc {a with index := 1})) == .num 42)
#guard match storeItem ⟨.int, .prvalue, "clause"⟩ ⟨1, 0⟩ [.drop] [] base with
  | .final (.fault (.unsupported "clause: empty operand stack")) => true
  | _ => false
#guard expect true (pendingScalars fun m a => do
  let saved ← m.offset (.ptr a) 2
  let alias ← m.designate saved
  let m ← m.initItem a (.num 1)
  let m ← m.write (.loc a) (.num 42)
  let premature := ub (m.write alias (.num 1))
  let m ← m.fillScalarTail a 1 (.num 0)
  return premature && (← m.load (.loc a)) == .num 42 && (← m.load alias) == .num 0 &&
    (← m.address alias) == saved)
#guard expect true (matrix fun m _ a x y => do
  let m ← m.beginArray a grid.ty
  let m ← m.initItem x (.num 7)
  let m ← m.fillScalarTail x 1 (.num 0)
  return (← m.load (.loc x)) == .num 7 && ub (m.load (.loc y)) && ub (m.write (.loc y) (.num 1)))
#guard expect true (memberPrefix fun m _ arr _ => do
  let ptr ← m.offset (← m.address arr) 1
  let saved ← m.designate ptr
  let early := ub (m.member saved owned.id)
  let (m, cell) ← attach m arr 42
  let (m, _) ← m.finishArray arr
  return early && (← m.address saved) == ptr && (← m.deref ptr) == cell &&
    (← m.load (← m.member saved owned.id)) == .num 42)

end MemoryTests

namespace MemoryTests

-- A name and its pointer already designate the reserved slot. Neither
-- binding a reference nor integer round-tripping changes the phase.
private def localSlot (check : Memory → Addr → Except Fault α) : Except Fault α := do
  let (m, a) ← base.enter.reserveLocal ⟨"i", .int, false⟩
  check m a

#guard expect true (localSlot fun m a => do
  let alias ← m.bind "r" true (← m.lookup "i")
  let p ← alias.address (← alias.lookup "r")
  let q ← alias.toPointer (← alias.toInteger p) (some .int)
  return q == .ptr a && alias.phaseAt a.block == some .reserved &&
    ub (alias.load (← alias.designate q)) && ub (alias.write (← alias.lookup "r") (.num 5)))
#guard expect true (localSlot fun m a => do
  let m ← m.initScalar a (.num 42)
  return m.phaseAt a.block == some .live && (← m.load (← m.lookup "i")) == .num 42 &&
    unsupported (m.initScalar a (.num 1)) && m.leave.phaseAt a.block == some .ended)
#guard expect true (localSlot fun m a => do
  let (next, b) ← m.leave.reserveLocal ⟨"i", .int, false⟩
  return a != b && next.phaseAt a.block == some .ended && next.phaseAt b.block == some .reserved &&
    ub (next.deref (.ptr a)) && next.phaseAt 0 == none && next.phaseAt next.blocks.size == none)
#guard ub (localSlot fun m a => m.beginDestruction (.loc a))
#guard unsupported (localSlot fun m a => m.record [] (some (.record "C")) (slot := some a))

private def phaseRecord (check : Memory → Addr → Except Fault α) : Except Fault α := do
  let ty := Ty.record "C"
  let (m, a) ← base.enter.reserveLocal ⟨"c", ty, false⟩
  check m a

#guard ub (phaseRecord fun m a => m.checkCall (.ptr a))
#guard ub (phaseRecord fun m a => m.member (.loc a) owned.id)
#guard expect true (phaseRecord fun m a => do
  let p ← m.address (← m.lookup "c")
  let (m, obj) ← m.record [owned] (some (.record "C")) (zeroed := true) (slot := some a)
  let cell ← m.member obj owned.id
  let pending := m.phaseAt a.block == some .constructing && ub (m.load cell) &&
    ub (m.write cell (.num 7)) && m.actions.isEmpty
  let m ← m.defaultMember (← slot m obj owned) owned.ty
  let m := m.onExit "C::~C" obj
  let during ← m.beginDestruction obj
  let after := during.endRecord obj
  return pending && obj == .loc a && (← during.address obj) == p &&
    m.phaseAt a.block == some .live && m.actions == [("C::~C", obj)] &&
    during.phaseAt a.block == some .destroying && (← during.load cell) == .num 0 &&
    ub (during.beginDestruction obj) && after.phaseAt a.block == some .ended &&
    ub (after.load cell) && ub (after.deref p))
#guard expect true (phaseRecord fun m a => do
  let (m, obj) ← m.record [] (some (.record "C")) (slot := some a)
  let (m, inner) ← m.record []
  let m := (m.onExit "inner" inner).onExit "outer" obj
  return m.actions == [("outer", obj), ("inner", inner)])
#guard expect true (phaseRecord fun m a => do
  let (m, obj) ← m.record [owned] (some (.record "C")) (slot := some a)
  let m ← m.initField obj owned (.num 42)
  let live := m.onExit "" obj
  let retiring ← live.implicitDestruction obj
  return retiring.phaseAt a.block == some .destroying &&
    (← retiring.load (← retiring.member obj owned.id)) == .num 42)

-- The array's complete-object phase differs from the phases of its cells.
#guard expect true (pendingScalars fun m a => do
  let m ← m.initItem a (.num 42)
  let some (some b) := m.blocks[a.block]? | throw (.unsupported "missing array")
  let m' ← m.fillScalarTail a 1 (.num 0)
  return b.phase == .constructing && Memory.cellPhase b 0 == .live &&
    Memory.cellPhase b 1 == .reserved && m'.phaseAt a.block == some .live)
#guard expect true (do
  let (m, arr) ← base.reserveArray leafTy 1 false classes
  let .loc a := arr | throw (.unsupported "missing array")
  let (m, x) ← attach m arr 42
  let .loc b := x | throw (.unsupported "missing element")
  let (m', _) ← m.finishArray arr
  return m.phaseAt a.block == some .constructing && m.phaseAt b.block == some .live &&
    m'.phaseAt a.block == some .live && m'.leave.phaseAt b.block == some .ended)

-- A surviving address is not evidence of a surviving object.
#guard expect true (nested fun m parent sub x => do
  let .loc a := sub | throw (.unsupported "expected child")
  let ptr ← m.address sub
  let during ← m.beginDestruction sub
  let endCell := during.finishDestruction (← m.member sub owned.id)
  let after := endCell.finishDestruction sub
  let released := after.finishDestruction parent
  return after.phaseAt a.block == some .ended && (← after.deref ptr) == sub &&
    (← after.address sub) == ptr && (← after.member parent child.id) == sub &&
    after.memberActions parent == [] && ub (after.member sub owned.id) &&
    ub (after.beginDestruction sub) && ub (after.implicitDestruction sub) &&
    ub (released.deref ptr) && (← released.load x) == .num 3)
#guard expect true (scalarMember fun m parent a => do
  let m ← m.beginArray a numbers.ty
  let m ← m.initItem a (.num 42)
  let m' := m.finishDestruction (.loc a)
  return (← m.load (.loc a)) == .num 42 && ub (m'.load (.loc a)) &&
    ub (m'.write (.loc a) (.num 1)) && (← m'.address (.loc a)) == .ptr a &&
    ub ((m'.finishDestruction parent).deref (.ptr a)))
#guard expect true (memberPrefix fun m parent arr elem => do
  let ptr ← m.address elem
  let m := (m.finishDestruction elem).finishDestruction arr
  return (← m.deref ptr) == elem && (← m.address elem) == ptr &&
    ub (m.member elem owned.id) && ub ((m.finishDestruction parent).deref ptr))
#guard expect true (do
  let (m, parent) ← base.record [child] (some (.record "Owner")) classes
  let a ← slot m parent child
  let (m, x) ← m.enter.record leaf.fields (some leafTy) classes (slot := some a)
  -- A failed initializer's provisional lexical owner cannot release
  -- the slot that belongs to the enclosing record.
  let held := (m.finishDestruction x).leave
  return (← held.address x) == .ptr a && held.memberActions parent == [] &&
    ub ((held.finishDestruction parent).deref (.ptr a)))
#guard expect true (diamond true true fun m top left right => do
  let m := m.finishDestruction right
  return (← m.baseCast [("C", false)] top) == right &&
    ub (m.baseCast [("A", true)] right) &&
    (← m.baseCast [("A", true)] left) == (← m.baseCast [("A", true)] top) &&
    ub ((m.finishDestruction top).address right))

#guard expect true (memberPrefix fun m owner arr first => do
  let (m, failed) ← startElement m arr 33
  let .loc a := failed | throw (.unsupported "missing pending element")
  let ptr ← m.address failed
  let held := m.finishDestruction failed
  let released := held.finishDestruction owner
  return held.memberActions arr == [("Leaf.dtor", first)] &&
    (← held.designate ptr) == failed && ub (held.member failed owned.id) &&
    unsupported (held.attachElement arr failed) && released.blocks[a.block]?.join.isNone)
#guard expect true (memberPrefix fun m owner arr _ => do
  let ptr ← m.offset (← m.address arr) 1
  let held := m.finishDestruction arr
  let slot ← held.designate ptr
  return (← held.address slot) == ptr && ub (held.member slot owned.id) &&
    ub ((held.finishDestruction owner).designate ptr))

end MemoryTests

namespace MemoryTests

-- [expr.eq]/3.1. Arithmetic extent and complete identity have different
-- roles. One owner may have both an element pointer and an array pointer.
private def wholeViews (check : Memory → Addr → Addr → Addr → Addr → Except Fault α) :
    Except Fault α := do
  let m ← base.enter.array "a" 2 [] .uninit (some .int)
  let m ← m.array "b" 2 [] .uninit (some .int)
  let .loc a ← m.lookup "a" | throw (.unsupported "missing a")
  let .loc b ← m.lookup "b" | throw (.unsupported "missing b")
  let (m, .ptr x) ← m.arrayAddress (.loc a) .int 2 | throw (.unsupported "missing &a")
  let (m, .ptr y) ← m.arrayAddress (.loc b) .int 2 | throw (.unsupported "missing &b")
  check m a b x y

#guard expect true (wholeViews fun m a _ x _ => do
  let (m', again) ← m.arrayAddress (.loc a) .int 2
  return m.completeExtent a.block == some (a.block, 2) &&
    m.completeExtent x.block == some (a.block, 1) &&
    again == .ptr x && m'.blocks.size == m.blocks.size)
#guard expect true (wholeViews fun m _ b x y => do
  let stop := {x with index := 1}
  return m.unspecifiedEq stop y && m.unspecifiedEq y stop && m.unspecifiedEq stop b &&
    m.unspecifiedEq x {b with index := 2})
#guard expect false (wholeViews fun m a _ x _ => do
  return m.unspecifiedEq {x with index := 1} a || m.unspecifiedEq x {a with index := 2})
#guard expect false (wholeViews fun m _ b x _ => do
  return m.unspecifiedEq {x with index := 1} {b with index := 1})
#guard expect true (wholeViews fun m a _ x y => do
  return m.leave.completeExtent x.block == none && m.leave.completeExtent a.block == none &&
    !m.leave.unspecifiedEq {x with index := 1} y)
#guard expect true (matrix fun m _ a x y => do
  let (m, .ptr p) ← m.arrayAddress (.loc a) (.array .int 3) 2 | throw (.unsupported "missing view")
  return [a, p, x, y].all fun w => (m.completeExtent w.block).isNone)

end MemoryTests

namespace MemoryTests

private def withInt (check : Memory → Addr → Except Fault α) : Except Fault α := do
  let (m, a) ← base.enter.reserveLocal ⟨"x", .int, false⟩
  let m ← m.initScalar a (.num 7)
  check m a

#guard expect true (withInt fun m a => do
  let (ended, p) ← m.changeScalar "x" .destroy
  let (reserved, q) ← ended.changeScalar "x" .reuse
  let live ← reserved.initScalar a (.num 40)
  let (again, r) ← live.changeScalar "x" .reuse
  let final ← again.initScalar a (.num 42)
  return p == a && q == a && r == a && m.liveScalar? "x" == some (a, 0) &&
    ended.liveScalar? "x" == none && reserved.liveScalar? "x" == none &&
    live.liveScalar? "x" == some (a, 1) && final.liveScalar? "x" == some (a, 2) &&
    m.blocks.size == final.blocks.size && ub (final.leave.deref (.ptr a)))
#guard expect true (withInt fun m a => do
  let (dead, _) ← m.changeScalar "x" .destroy
  let (reserved, _) ← dead.changeScalar "x" .reuse
  return [dead, reserved].all fun s =>
    expect (.ptr a) (s.address (.loc a)) && expect (.loc a) (s.deref (.ptr a)) &&
    ub (s.load (.loc a)) && ub (s.write (.loc a) (.num 1)) &&
    unsupported (s.changeScalar "x" .destroy))
#guard expect true (withInt fun m a => do
  let m ← m.bind "ref" true (.loc a)
  let token ← m.toInteger (.ptr a)
  let (reserved, _) ← m.enter.changeScalar "x" .reuse
  let live ← reserved.initScalar a (.num 42)
  let ptr ← live.leave.toPointer token (some .int)
  return ptr == .ptr a && (← live.leave.load (← live.leave.lookup "ref")) == .num 42 &&
    unsupported (live.changeScalar "ref" .reuse) && ub (live.leave.leave.deref ptr))
-- Only the owner has changeScalar/cancelPlacement authority. The
-- selected operation recovers that owner from an alias at the same address.
#guard expect true (withInt fun m a => do
  let m ← m.enter.bind "r" true (.loc a)
  let (x, ended, p) ← m.changeSelected "r" .destroy
  let (y, pending, q) ← ended.changeSelected "r" .reuse
  let gap ← pending.cancelPlacement y q
  let (z, retry, t) ← gap.changeSelected "r" .reuse
  let live ← retry.initScalar t (.num 42)
  return [x, y, z].all (· == "x") && [p, q, t].all (· == a) &&
    live.leave.liveScalar? "x" == some (a, 2) && (← live.leave.load (.loc a)) == .num 42 &&
    unsupported (live.leave.changeSelected "r" .reuse) && ub (live.leave.leave.deref (.ptr a)))
#guard unsupported (withInt fun m a => do
  let m ← m.bind "r" true (.loc a)
  -- A different active binding for the owner ID must not redirect the change.
  let (m, other) ← m.enter.reserveLocal ⟨"x", .int, false⟩
  (← m.initScalar other (.num 0)).changeSelected "r" .destroy)
#guard unsupported (withInt fun m a => do
  -- Deliberately malformed one-past binding to a genuine scalar block.
  let s := { names := [("r", {a with index := 1})] : Scope }
  ({m with scopes := s :: m.scopes}).changeSelected "r" .reuse)
#guard unsupported (do
  let m ← base.array "x" 1 [.num 1] .uninit (some .int)
  let m ← m.bind "r" true (← m.lookup "x")
  m.changeSelected "r" .reuse)
#guard unsupported (withInt fun m a => do
  let m ← m.bind "r" true (.loc a)
  m.constantContext.changeSelected "r" .reuse)
-- Vacuous initialization permits an ordinary first write. Access to a
-- reserved slot and an early read of its live successor fail distinctly.
#guard expect true (withInt fun m a => do
  let m ← m.bind "ref" true (.loc a)
  let (mid, p) ← m.changeScalar "x" .reuse
  let live ← mid.initScalar p .uninit
  let .error (.ub "object outside its lifetime") := mid.load (.loc a) | return false
  let .error (.ub "read of indeterminate value") := live.load (.loc a) | return false
  let after ← live.write (← live.lookup "ref") (.num 42)
  return live.liveScalar? "x" == some (a, 1) && after.liveScalar? "x" == some (a, 1) &&
    (← after.load (.loc p)) == .num 42 && unsupported (after.initScalar a (.num 9)) &&
    ub (after.leave.deref (.ptr p)))
#guard expect true (withInt fun m a => do
  let (mid, _) ← m.changeScalar "x" .reuse
  let gap ← mid.cancelPlacement "x" a
  let (again, p) ← gap.changeScalar "x" .reuse
  let live ← again.initScalar p .uninit
  let (ended, _) ← live.changeScalar "x" .destroy
  return live.liveScalar? "x" == some (a, 2) && unsupported (live.cancelPlacement "x" p) &&
    ended.liveScalar? "x" == none && ub (ended.write (.loc a) (.num 1)))

-- Cancellation never revives the old generation or substitutes an alias
-- for the declaration that owns the slot. A retry has its own generation.
#guard expect true (withInt fun m a => do
  let m ← m.bind "ref" true (.loc a)
  let m ← m.bind "other" false (.num 10)
  let (pending, _) ← m.changeScalar "x" .reuse
  let gap ← pending.cancelPlacement "x" a
  let (again, p) ← gap.changeScalar "x" .reuse
  let live ← again.initScalar p (.num 42)
  return p == a && gap.phaseAt a.block == some .ended && gap.liveScalar? "x" == none &&
    (← gap.address (← gap.lookup "ref")) == .ptr a && ub (gap.load (.loc a)) &&
    ub (gap.write (.loc a) (.num 8)) && unsupported (gap.cancelPlacement "x" a) &&
    live.liveScalar? "x" == some (a, 2) && (← live.load (.loc p)) == .num 42 &&
    (← live.load (← live.lookup "other")) == .num 10)
#guard unsupported (withInt fun m a => m.cancelPlacement "x" a)
#guard unsupported (withInt fun m a => do
  let (mid, _) ← m.changeScalar "x" .reuse
  mid.cancelPlacement "x" {a with index := 1})
#guard unsupported (withInt fun m a => do
  let (mid, _) ← m.changeScalar "x" .reuse
  mid.leave.cancelPlacement "x" a)
#guard unsupported (withInt fun m a => do
  let m ← m.bind "ref" true (.loc a)
  let (mid, _) ← m.changeScalar "x" .reuse
  mid.cancelPlacement "ref" a)
#guard unsupported (withInt fun m _ => m.constantContext.changeScalar "x" .reuse)
#guard unsupported (withInt fun m _ => m.leave.changeScalar "x" .reuse)
#guard unsupported (do
  let m ← base.array "x" 1 [.num 1] .uninit (some .int)
  m.changeScalar "x" .reuse)
#guard unsupported (do
  let (m, _) ← base.reserveLocal ⟨"x", .int, false⟩
  m.changeScalar "x" .reuse)
#guard unsupported (do
  let (m, a) ← base.reserveLocal ⟨"x", .uint, false⟩
  (← m.initScalar a (.num 7)).changeScalar "x" .reuse)

end MemoryTests

namespace MemoryTests

-- A completed prvalue has one destruction obligation. Transferring it
-- must not detach another object in the same full-expression.
#guard expect true (fixture fun m obj _ => do
  let m := m.onExit "E" obj
  let (m, other) ← m.record []
  let m := m.onExit "G" other
  let some t := m.completed? obj | throw (.unsupported "missing completed prvalue")
  let moved := m.transfer t .exception
  let field ← m.member obj "own"
  let ptr ← m.address obj
  return t.dtor == "E" && moved.actions == [("G", other)] &&
    (moved.completed? obj).isNone && (← moved.leave.address obj) == ptr &&
    (← moved.leave.load field) == .num 9 && ub (moved.leave.address other) &&
    ub (moved.leave.free false ptr) && ub ((moved.leave.finishDestruction obj).load field))
#guard expect true (fixture fun m obj _ => do
  let m := m.onExit "" obj
  let some t := m.completed? obj | throw (.unsupported "missing completed prvalue")
  let moved := m.transfer t .exception
  let .loc a := obj | throw (.unsupported "expected location")
  return moved.actions.isEmpty && (moved.blocks[a.block]?.join.bind (·.destructor)) == some "" &&
    (moved.completed? obj).isNone && moved.leave.phaseAt a.block == some .live)
#guard expect true (fixture fun m obj _ => pure (m.completed? obj).isNone)
#guard expect true (fixture fun m obj _ => pure ((m.onExit "E" obj).enter.completed? obj).isNone)
#guard expect true (fixture fun m obj _ => do
  let during ← (m.onExit "E" obj).beginDestruction obj
  return (during.completed? obj).isNone)
#guard expect true (fixture fun m obj _ => do
  let m := m.onExit "E" obj
  return (m.completed? (← m.member obj "own")).isNone && (m.completed? (← m.address obj)).isNone)

private def variants : UnionData := {fields := [⟨"x", .int, false⟩, ⟨"y", .int, false⟩]}
private def firstVariant := variants.store "x" 41
private def otherVariant := firstVariant.store "y" 42
#guard (variants.read "x").isNone
#guard firstVariant.generation == 1
#guard (firstVariant.store "x" 42).generation == 1
#guard (firstVariant.store "x" 42).read "x" == some 42
#guard otherVariant.generation == 2
#guard (otherVariant.read "x").isNone
#guard otherVariant.read "y" == some 42
#guard (otherVariant.store "x" 41).generation == 3
#guard ((otherVariant.store "x" 41).read "y").isNone

private def unionFixture (test : Memory → Addr → Checked Bool) : Checked Bool := do
  let (m, a) ← base.enter.reserveLocal ⟨"u", .record "U", false⟩
  test m a

#guard expect true (unionFixture fun m a => do
  let initial ← m.unionSlot (.initial a variants.fields) none
  let empty := initial.publish m initial.data
  let current ← empty.unionSlot (.named "u") (some "x")
  return m.phaseAt a.block == some .reserved && ub (m.unionSlot (.named "u") (some "x")) &&
    empty.phaseAt a.block == some .live && current.data.active.isNone &&
    unsupported (empty.unionSlot (.initial a variants.fields) none) &&
    unsupported (empty.unionSlot (.named "u") (some "missing")) &&
    unsupported (empty.unionSlot (.named "u") none))

#guard expect true (unionFixture fun m a => do
  let initial ← m.unionSlot (.initial a variants.fields) (some "x")
  let m := initial.publish m firstVariant
  let slot ← m.unionSlot (.named "u") (some "y")
  let out := slot.publish m (slot.data.store "y" 42)
  let selected ← out.unionSlot (.named "u") (some "y")
  return selected.addr == a && selected.data.read "y" == some 42 &&
    (selected.data.read "x").isNone && selected.data.generation == 2 &&
    selected.block.generation == initial.block.generation && out.blocks.size == m.blocks.size &&
    out.actions.isEmpty && out.leave.phaseAt a.block == some .ended &&
    (out.leave.blocks[a.block]?.join).isNone)

-- A plain memory store has no direct-member syntax and cannot select y.
#guard expect true (unionFixture fun m a => do
  let initial ← m.unionSlot (.initial a variants.fields) (some "x")
  let m := initial.publish m firstVariant
  let out ← m.write (.loc a) (.num 7)
  let current ← out.unionSlot (.named "u") (some "x")
  return current.data.read "x" == some 41 && (current.data.read "y").isNone)

end MemoryTests

namespace MemoryTests

-- [class.temporary]/6. The result is reserved first and completes last.
-- Two unrelated temporaries stay behind in reverse completion order.
#guard expect true (do
  let (m, .loc old) ← base.record [] | throw (.unsupported "missing outer object")
  let (m, .loc root) ← (m.onExit "old" (.loc old)).enter.record [linked]
    | throw (.unsupported "missing root")
  let (m, .loc a) ← m.record [] | throw (.unsupported "missing first temporary")
  let (m, .loc ref) ← (m.onExit "a" (.loc a)).record [owned]
    | throw (.unsupported "missing referent")
  let m ← m.initField (.loc ref) owned (.num 42)
  let cell ← m.member (.loc ref) owned.id
  let m ← (m.onExit "ref" (.loc ref)).markExtension cell
  let m ← m.initField (.loc root) linked cell
  let (m, .loc b) ← m.record [] | throw (.unsupported "missing second temporary")
  let m := (m.onExit "b" (.loc b)).onExit "root" (.loc root)
  let out ← m.promote (.loc root)
  let [inner, outer] := out.scopes | throw (.unsupported "wrong scope count")
  let after := out.leave
  return inner.owned == [b.block, a.block] && inner.extended.isEmpty &&
    outer.owned == [root.block, ref.block, old.block] &&
    out.actions == [("b", .loc b), ("a", .loc a)] &&
    after.actions == [("root", .loc root), ("ref", .loc ref), ("old", .loc old)] &&
    ub (after.address (.loc a)) && ub (after.address (.loc b)) &&
    (← after.load (← after.member (.loc root) linked.id)) == .num 42 &&
    ub (after.leave.load cell))

-- Mark order is irrelevant. Independent lifetime extensions keep the
-- reverse completion order, including a scalar between two destructors.
#guard expect true (do
  let (m, first) ← base.enter.record []
  let (m, scalar) ← (m.onExit "first" first).materialize .int (.num 42)
  let (m, last) ← m.record []
  let m := m.onExit "last" last
  let m ← (← m.markExtension scalar).markExtension first
  let out ← m.promote last
  return out.actions.isEmpty && out.leave.actions == [("last", last), ("", scalar), ("first", first)] &&
    (← out.leave.load scalar) == .num 42 && ub (out.leave.leave.load scalar))

-- Repeated marks of a member and its owner select a single obligation.
#guard expect true (fixture fun m obj _ => do
  let cell ← m.member obj owned.id
  let m := m.onExit "owner" obj
  let (id, _, _, _) ← m.extensionTarget cell
  let m ← (← m.markExtension cell).markExtension obj
  let out ← m.promote cell
  let outer :: _ := out.leave.scopes | throw (.unsupported "missing outer scope")
  return out.actions.isEmpty && outer.owned.count id == 1 &&
    out.leave.actions == [("owner", obj)] && unsupported (out.promote cell))

-- Exceptional exit bypasses promotion. Both marked and unmarked objects
-- are still destroyed here, leaving the enclosing binding untouched.
#guard expect true (fixture fun m obj external => do
  let m := m.onExit "first" obj
  let (m, other) ← (← m.markExtension obj).record []
  let m := m.onExit "second" other
  let unwound := m.leave
  return m.actions == [("second", other), ("first", obj)] &&
    unwound.actions.isEmpty && ub (unwound.address other) && ub (unwound.address obj) &&
    (← unwound.load external) == .num 7)

-- Committing a nested initializer must preserve the enclosing marks,
-- without implicitly marking the inner result for another extension.
#guard expect true (do
  let (m, a) ← base.enter.materialize .int (.num 40)
  let (m, root) ← (← m.markExtension a).materialize .int (.num 2)
  let (m, inner) ← m.enter.materialize .int (.num 9)
  let m := (← m.promote inner).leave
  let out := (← m.promote root).leave
  return (← m.load inner) == .num 9 && ub (out.load inner) &&
    (← out.load a) == .num 40 && (← out.load root) == .num 2 &&
    ub (out.leave.load a) && ub (out.leave.load root))

-- A reference member designating an older object gives no ownership
-- of that object to the current initializer.
#guard unsupported (fixture fun m obj _ => do m.markExtension (← m.member obj linked.id))
#guard unsupported (fixture fun m obj _ => m.enter.promote obj)
#guard unsupported (fixture fun m obj _ => do m.markExtension (← m.address obj))
#guard unsupported (do
  let (m, obj) ← base.materialize .int (.num 1)
  m.extensionTarget obj)
#guard unsupported (do
  let (m, obj) ← base.enter.newException .int (.num 1)
  m.markExtension obj)
#guard ub (base.enter.extensionTarget (.loc .null))
#guard ub (do
  let (m, obj) ← base.enter.materialize .int (.num 1)
  m.leave.enter.markExtension obj)
#guard ub (do
  let (m, .loc a) ← base.enter.materialize .int (.num 1) | throw (.unsupported "missing scalar")
  m.promote (.loc {a with index := 1}))

end MemoryTests

namespace MemoryTests

-- The final glvalue can be a pre-existing object. With no selected
-- materialization, even a completed object stays in the initializer.
#guard expect true (fixture fun m obj external => do
  let m := m.onExit "local" obj
  let out ← m.commitMarked
  return out.actions == [("local", obj)] && out.leave.actions.isEmpty &&
    ub (out.leave.address obj) && (← out.leave.load external) == .num 7)

-- Selection order and duplicate marks cannot reorder or duplicate
-- cleanup. The caller already owns a live object and its destructor.
#guard expect true (do
  let (m, .loc old) ← base.record [] | throw (.unsupported "missing old object")
  let (m, .loc first) ← (m.onExit "old" (.loc old)).enter.record []
    | throw (.unsupported "missing first object")
  let (m, .loc localObj) ← (m.onExit "first" (.loc first)).record []
    | throw (.unsupported "missing local object")
  let (m, .loc last) ← (m.onExit "local" (.loc localObj)).record []
    | throw (.unsupported "missing last object")
  let m ← (m.onExit "last" (.loc last)).markExtension (.loc last)
  let m ← (← m.markExtension (.loc last)).markExtension (.loc first)
  let out ← m.commitMarked
  let [inner, outer] := out.scopes | throw (.unsupported "wrong scope count")
  let again ← out.commitMarked
  return inner.owned == [localObj.block] && inner.extended.isEmpty &&
    outer.owned == [last.block, first.block, old.block] &&
    again.actions == [("local", .loc localObj)] &&
    again.leave.actions == [("last", .loc last), ("first", .loc first), ("old", .loc old)] &&
    ub (again.leave.address (.loc localObj)) && ub (again.leave.leave.address (.loc first)))

-- A nested commit adds ownership to the enclosing scope but never
-- joins the list of marks already waiting there for a later commit.
#guard expect true (do
  let (m, outer) ← base.enter.materialize .int (.num 40)
  let (m, inner) ← (← m.markExtension outer).enter.materialize .int (.num 2)
  let m := (← (← m.markExtension inner).commitMarked).leave
  let out := (← m.commitMarked).leave
  return (← m.load inner) == .num 2 && (← out.load outer) == .num 40 &&
    ub (out.load inner) && ub (out.leave.load outer))

-- A subobject mark selects the whole object. No result location is
-- required by the commit, including when a different glvalue escapes.
#guard expect true (fixture fun m obj external => do
  let cell ← m.member obj owned.id
  let out := (← (← (m.onExit "owner" obj).markExtension cell).commitMarked).leave
  return out.actions == [("owner", obj)] && (← out.load cell) == .num 9 &&
    (← out.load external) == .num 7 && ub (out.leave.load cell))

#guard unsupported base.commitMarked
#guard unsupported ({base with scopes := []} : Memory).commitMarked

end MemoryTests

namespace ArrayTests

private def entry (t : Ty) : Info := ⟨t, .prvalue, "local.cpp:3:2"⟩
private def int := entry .int
private def arr := entry (.array .int 3)
private def program : Program := {funcs := [], records := [{name := "C", fields := []}]}
private def decl (e : Expr) (t : Ty := arr.ty) :=
  declareArray program ⟨"x", t, false⟩ e [] [] {}

private def error (s : State) (msg : String) : Bool :=
  match s with
  | .final (.fault (.unsupported m)) => m == "local.cpp:3:2: " ++ msg
  | _ => false

private def v := Expr.lit int 41

-- Both scopes bind the same reserved array and schedule exactly the
-- explicit prefix. The second element cannot yet be read.
private def prefixReady (temp : Bool) : Bool :=
  let init := Expr.initList arr [v, v]
  let s := decl (if temp then .cleanup arr init else init)
  match s with
  | .live (.eval _ :: .storeItem _ a :: .eval _ :: .storeItem _ b ::
      .fillTail _ c n _ :: .push (.loc d) :: k) [] m =>
    a == c && b == {c with index := 1} && c == d && n == 2 &&
    m.phaseAt a.block == some .constructing &&
    (m.lookup "x").toOption == some (.loc a) && (m.load (.loc b)).toOption.isNone &&
    if temp then k.length == 3 && m.scopes.length == 2 else k.length == 1 && m.scopes.length == 1
  | _ => false

#guard prefixReady false
#guard prefixReady true
#guard error (decl v .int) "expected array declaration"
#guard error (decl v) "invalid local array initializer"
#guard error (decl (.lit arr 1)) "expected local array initializers"
#guard error (decl (.initList arr [v, v, v, v])) "excess local array initializers"

private def rows (t : Ty) (fill : Option Expr) :=
  let ty := Ty.array (.array t 2) 2
  decl (.recordArray (entry ty) [] fill) ty

#guard error (rows (.record "C") none) "missing class initializer"
#guard match rows .int none with
  | .live [.startRows _ a 2 none, .drop] [] m => (m.lookup "x").toOption == some (.loc a)
  | _ => false
#guard match rows .int (some (.initList (entry (.array .int 2)) [])) with
  | .live [.startRows _ a 2 (some ([], some _)), .drop] [] m => (m.lookup "x").toOption == some (.loc a)
  | _ => false

private def classArray := Ty.array (.record "C") 2
private def make := Expr.construct (entry (.record "C")) "" []
#guard match decl (.recordArray (entry classArray) [make] (some make)) classArray with
  | .live [.arrayNext _ a 2 [_] (some _), .drop] [] m => (m.lookup "x").toOption == some a
  | _ => false

private def dynamicRows (n : Int) (fill : Option Expr := none) : State :=
  let i := entry (.array (.array (.record "C") 2) 0)
  startArray i [] fill [.drop] (reserveComposite program i true [] [.num n, .num 9] {})

private def noRow (fill : Option Expr) : Bool :=
  match dynamicRows 0 fill with
  | .live [.arrayNext _ (.loc a) 0 [] none, .drop] [.num 9] m =>
    m.phaseAt a.block == some .constructing &&
    match m.finishArray (.loc a) with
    | .ok (out, .ptr b) => a == b && out.leave.phaseAt a.block == some .live &&
      (out.leave.finishDestruction (.loc b)).phaseAt a.block == some .ended
    | _ => false
  | _ => false

#guard noRow none
#guard noRow (some make)
#guard error (dynamicRows 1) "missing class initializer"
#guard error (dynamicRows (-1)) "throwing array allocation"

end ArrayTests

namespace DynamicStorageTests

private def failed (x : Except Fault α) : Bool := x.toOption.isNone

private def sample (n : Nat) : Except Fault Bool := do
  let m := ({} : Memory).enter
  let (r, a) ← m.reserveScalarArray .int n
  let (mid, _) ← r.materialize .int (.num 9)
  unless mid.leave.phaseAt a.block == some .ended &&
      failed (mid.releaseScalarArray a) &&
      failed (mid.fillScalarTail a 1 (.num 0)) do return false
  let (q, i) ← if n == 0 then pure (mid, 0) else do
    let q ← mid.initItem a (.num 8)
    unless q.leave.phaseAt a.block == some .ended && failed (q.fillScalarTail a 0 (.num 0)) do
      throw (.unsupported "rollback")
    pure (q, 1)
  let filled ← q.fillScalarTail a i (.num 0)
  unless failed (filled.fillScalarTail a i (.num 1)) &&
      failed (filled.enter.releaseScalarArray a) do return false
  let out ← filled.releaseScalarArray a
  unless failed (out.releaseScalarArray a) && out.leave.phaseAt a.block == some .live do return false
  if n > 0 then
    unless (← out.leave.load (.loc a)) == .num 8 do return false
  if n > 1 then
    unless (← out.leave.load (.loc ⟨a.block, n-1⟩)) == .num 0 do return false
  return (← out.leave.free true (.ptr a)).phaseAt a.block == some .ended

#guard (sample 0).toOption == some true
#guard (sample 1).toOption == some true
#guard (sample 12).toOption == some true
#guard (sample (2^32-1)).toOption == some true
#guard failed (sample (2^32))
#guard failed (({} : Memory).reserveScalarArray (.array .int 3) 4)
#guard failed (({} : Memory).reserveScalarArray (.record "A") 4)
#guard failed (({} : Memory).reserveScalarArray .void 4)
#guard failed (({scopes := []} : Memory).reserveScalarArray .int 4)
#guard (do
  let (out, x) ← ({} : Memory).newLengthException
  let .loc a := x | return false
  return out.leave.phaseAt a.block == some .live &&
    (out.leave.endException x).phaseAt a.block == some .ended : Except Fault Bool).toOption == some true

end DynamicStorageTests

namespace DefaultStorageTests

private def sample (n : Nat) : Except Fault Bool := do
  let old ← ({} : Memory).bind "a" false (.num 7)
  let (mid, a) ← old.enter.reserveLocalArray "a" .int n
  let last := {a with index := n-1}
  unless (← mid.lookup "a") == .loc a && mid.phaseAt a.block == some .constructing &&
      MemoryTests.unsupported (mid.fillScalarTail a 1 .uninit) do return false
  let .error (.ub "array element outside its lifetime") := mid.load (.loc last) | return false
  let out ← mid.fillScalarTail a 0 .uninit
  let .error (.ub "read of indeterminate value") := out.load (.loc last) | return false
  let written ← out.write (.loc last) (.num 42)
  unless n == 1 || MemoryTests.ub (written.load (.loc a)) do return false
  return out.phaseAt a.block == some .live && (← written.load (.loc last)) == .num 42 &&
    MemoryTests.unsupported (written.fillScalarTail a 0 (.num 0)) &&
    MemoryTests.unsupported (out.fillScalarTail a n .uninit) &&
    (← written.leave.load (← written.leave.lookup "a")) == .num 7 &&
    MemoryTests.ub (written.leave.load (.loc last))

#guard (sample 1).toOption == some true
#guard (sample 4).toOption == some true
#guard (sample (2^32-1)).toOption == some true
#guard MemoryTests.unsupported (({} : Memory).reserveLocalArray "a" .int (2^32))
#guard MemoryTests.unsupported (({scopes := []} : Memory).reserveLocalArray "a" .int 2)

private def start (ty : Ty) (ref := false) (m : Memory := {}) : State :=
  uninitialized ⟨ty, .lvalue, "test"⟩ ⟨"x", ty, ref⟩ [.drop] [.num 9] m

private def rejected (s : State) : Bool :=
  match s with
  | .final (.fault (.unsupported _)) => true
  | _ => false

#guard rejected (start .int true)
#guard rejected (start .void)
#guard rejected (start (.record "C"))
#guard rejected (start (.array .int 0))
#guard rejected (start (.array .void 2))
#guard rejected (start (.array (.array .int 2) 2))
#guard rejected (start .bool false {scopes := []})
#guard rejected (start (.array .float32 2) false {scopes := []})
#guard match start (.ptr .int) with
  | .live [.initLocal _ x a, .drop] [.uninit, .num 9] m =>
    m.phaseAt a.block == some .reserved && (m.lookup x.id).toOption == some (.loc a)
  | _ => false
#guard match start (.array .ulong 4) with
  | .live [.defaultArray _ a, .drop] [.num 9] m =>
    m.phaseAt a.block == some .constructing && (m.lookup "x").toOption == some (.loc a)
  | _ => false

end DefaultStorageTests

namespace ClassStorageTests

open MemoryTests

private def cls : Record := {name := "C", fields := [linked, owned], dtor := some "C.dtor"}
private def prog (r : Record := cls) : Program := {funcs := [], records := [r]}
private def info : Info := ⟨.record "C", .prvalue, "place.cpp:3:2"⟩

-- Use declaration and constructor storage, including the original implicit
-- destructor and a later local whose exit must stay ahead of that destructor.
private def withClass (test : Memory → ClassKey → Addr → Except Fault Bool)
    (dtor : Option String := cls.dtor) : Bool := expect true (do
  let m ← base.bind "external" false (.num 7)
  let (m, a) ← m.enter.reserveLocal ⟨"obj", .record "C", false⟩
  let (m, obj) ← m.record cls.fields (some (.record "C")) (slot := some a)
  let m ← m.initField obj linked (← m.lookup "external")
  let m ← m.initField obj owned (.num 9)
  let .loc field ← m.member obj "own" | return false
  let m ← (m.onExit (dtor.getD "") obj).bind "alias" true obj
  let m ← m.bind "later" false (.num 4)
  let some key := m.classSlot? (prog {cls with dtor}) "obj" "C" | return false
  unless key == ⟨a, "obj", "C", dtor.getD ""⟩ do return false
  test m key field)

private def generations (m : Memory) (k : ClassKey) (field : Addr) (n : Nat) : Bool :=
  [k.addr, field].all fun a => m.blocks[a.block]?.join.any (·.generation == n)

-- [basic.life]/6–8. Reuse changes identity immediately. An old ordinary
-- member pointer follows its replacement, while the reference can rebind.
#guard withClass fun m k f => do
  let ptr ← m.address (.loc f)
  let external ← m.member (.loc k.addr) "link"
  let later ← m.lookup "later"
  let gap ← m.changeClass k .reserve
  unless generations m k f 0 && generations gap k f 1 &&
      gap.phaseAt k.addr.block == some .reserved && gap.phaseAt f.block == some .reserved &&
      (← gap.address (.loc f)) == ptr && ub (gap.load (.loc f)) &&
      ub (gap.write (.loc f) (.num 1)) && ub (gap.member (.loc k.addr) "own") &&
      ub (gap.beginDestruction (.loc k.addr)) do return false
  let ctor ← gap.changeClass k (.start false)
  unless ctor.phaseAt k.addr.block == some .constructing && ctor.phaseAt f.block == some .reserved &&
      ub (ctor.member (.loc k.addr) "link") && ub (ctor.load (.loc f)) do return false
  let ctor ← ctor.initField (.loc k.addr) linked later
  let ctor ← ctor.initField (.loc k.addr) owned (.num 42)
  let out ← ctor.changeClass k .publish
  let alias ← out.lookup "alias"
  return generations out k f 1 && out.blocks.size == m.blocks.size &&
    out.phaseAt k.addr.block == some .live && out.phaseAt f.block == some .live &&
    (← out.member alias "own") == .loc f && (← out.load (← out.deref ptr)) == .num 42 &&
    (← out.member alias "link") == later && (← out.load external) == .num 7 &&
    out.actions == [("", later), ("C.dtor", alias)] && ub (out.leave.deref ptr)

private def defaulted (zeroed : Bool) := withClass fun m k f => do
  let gap ← m.changeClass k .reserve
  let ctor ← gap.changeClass k (.start zeroed)
  let ctor ← ctor.initField (.loc k.addr) linked (← m.lookup "external")
  let ctor ← ctor.defaultMember f .int
  let live ← ctor.changeClass k .publish
  match live.load (.loc f) with
  | .ok (.num 0) => return zeroed
  | .error (.ub "read of indeterminate value") => return !zeroed
  | _ => return false

#guard defaulted true
#guard defaulted false

-- Fail before the constructor, after initializing a scalar member, or
-- retire at explicit destruction. Only a retry discharges the obligation.
private def retire (fromPhase : Phase) := withClass fun m k f => do
  let before ← match fromPhase with
    | .destroying => m.beginDestruction (.loc k.addr)
    | .constructing => do
      let gap ← m.changeClass k .reserve
      let ctor ← gap.changeClass k (.start false)
      ctor.initField (.loc k.addr) owned (.num 17)
    | _ => m.changeClass k .reserve
  let n := if fromPhase == .destroying then 0 else 1
  let dead ← before.changeClass k (.retire info.atLoc)
  let retry ← dead.changeClass k .reserve
  let .final (.fault (.ub msg)) := autoDestroy (prog cls) k.dtor (.loc k.addr) [] [] dead
    | return false
  return before.phaseAt k.addr.block == some fromPhase && generations dead k f n &&
    dead.phaseAt f.block == some .ended && dead.phaseAt k.addr.block == some .ended &&
    ub (dead.load (.loc f)) && ub (dead.member (.loc k.addr) "own") &&
    (← dead.load (← m.lookup "external")) == .num 7 && dead.actions == m.actions &&
    msg == "place.cpp:3:2: destruction outside its lifetime" &&
    generations retry k f (n + 1) && (missingReplacement retry (.loc k.addr)).isNone &&
    retry.classSlot? (prog cls) "obj" "C" == some k && retry.actions == m.actions

#guard retire .reserved
#guard retire .constructing
#guard retire .destroying
#guard withClass (fun m k f => do
  let during ← m.beginDestruction (.loc k.addr)
  let dead ← during.changeClass k (.retire info.atLoc)
  return dead.actions.isEmpty && (missingReplacement dead (.loc k.addr)).isNone &&
    ub (dead.load (.loc f)) && (← dead.changeClass k .reserve).actions == m.actions) none

-- Every phase permits only its prescribed outgoing class edits.
#guard withClass fun m k _ => do
  let gap ← m.changeClass k .reserve
  let ctor ← gap.changeClass k (.start false)
  let during ← m.beginDestruction (.loc k.addr)
  let endOp := Memory.ClassAction.retire info.atLoc
  let dead ← during.changeClass k endOp
  let permits := fun (a : Memory) (ops : List Memory.ClassAction) =>
    [Memory.ClassAction.reserve, .start false, .start true, .publish, endOp].all fun op =>
      if ops.contains op then (a.changeClass k op).toOption.isSome
      else unsupported (a.changeClass k op)
  return permits m [.reserve] && permits gap [.start false, .start true, endOp] &&
    permits ctor [.publish, endOp] && permits during [endOp] && permits dead [.reserve] &&
    unsupported (dead.leave.changeClass k .reserve)

-- A continuation must revalidate the complete key, even if another
-- declaration with the same ID is visible or the receiver has an alias.
private def stale (m : Memory) (k : ClassKey) : Bool :=
  match applyClass (prog cls) info m k .reserve (fun out => .live [] [] out) with
  | .final (.fault (.unsupported "place.cpp:3:2: invalid class destination")) => true
  | _ => false

#guard withClass fun m k _ => return stale m {k with dtor := ""}
#guard withClass fun m k _ => return stale m {k with id := "alias"}
#guard withClass fun m k _ => return stale m {k with addr.index := 1}
#guard withClass fun m k _ => return stale m.leave k
#guard withClass fun m k _ =>
  let interior := {k.addr with index := 1}
  let s : Scope := {
    names := [(k.id, interior)], owned := [interior.block], exits := [(k.dtor, .loc interior)] }
  return (Memory.classSlot? {m with scopes := [s]} (prog cls) k.id k.name).isNone
#guard withClass fun m k _ => do
  let (shadow, _) ← m.enter.reserveLocal ⟨"obj", .record "C", false⟩
  return stale shadow k && !stale shadow.leave k
#guard withClass fun m k _ =>
  return stale {m with scopes := {constantStart := some m.blocks.size} :: m.scopes} k
#guard withClass fun m k _ =>
  return stale {m with scopes := m.scopes.map fun s => {s with exits := []}} k
#guard withClass fun m k _ =>
  return stale {m with scopes := m.scopes.map fun s => {s with owned := []}} k

-- Malformed storage must not gain authority from a valid name and exit.
private def forged (member : Bool) (edit : Block → Block) := withClass fun m k f => do
  let j := if member then f.block else k.addr.block
  let some b := m.blocks[j]?.join | return false
  return stale {m with blocks := m.blocks.setIfInBounds j (some (edit b))} k

#guard forged false fun b => {b with localDecl := none}
#guard forged false fun b => {b with ty := some (.record "Other")}
#guard forged false fun b => {b with storage := .dynamic false}
#guard forged false fun b => {b with position := some (7, 0)}
#guard forged false fun b => {b with elements := some #[]}
#guard forged false fun b => {b with arraySite := some ⟨1, 0⟩}
#guard forged false fun b => {b with scalarPrefix := some 0}
#guard forged false fun b => {b with fields := b.fields.reverse}
#guard forged true fun b => {b with position := none}
#guard forged true fun b => {b with storage := .auto}
#guard forged true fun b => {b with ty := some .long}
#guard forged true fun b => {b with scalarPrefix := some 0}
#guard forged true fun b => {b with arraySite := some ⟨1, 0⟩}
#guard forged true fun b => {b with destructor := some "member.dtor"}
#guard withClass fun m _ _ =>
  return [ {cls with virtualDtor := true}, {cls with virtuals := [("f", "C.f")]},
    {cls with fields := [linked, {owned with ty := .array .int 1}]} ].all fun r =>
      (m.classSlot? (prog r) "obj" "C").isNone

-- [dcl.init.ref], [basic.life]/6–8. An X& can select a class destination,
-- but only the original declaration can authorize the saved continuation.
#guard withClass fun m k f => do
  let inner ← m.enter.bind "second" true (← m.lookup "alias")
  let names := ["obj", "alias", "second"]
  return (names.all fun id => inner.localOwner? id == some k.id &&
    inner.classTarget? (prog cls) id "C" == some k) &&
    (inner.classSlot? (prog cls) "second" "C").isNone && generations inner k f 0

#guard withClass fun m k f => do
  let inner ← m.enter.bind "second" true (← m.lookup "alias")
  let .live [.eval _, .commitClass _ saved] [] gap :=
    classPlacement (prog cls) info inner "second" "C" (.construct info "" []) [] [] | return false
  unless saved == k && generations gap k f 1 && (gap.leave.localOwner? "second").isNone &&
      gap.leave.classTarget? (prog cls) "alias" "C" == some k do return false
  let .live [] [] ctor := applyClass (prog cls) info gap.leave saved (.start false)
    (fun out => .live [] [] out) | return false
  let ctor ← ctor.initField (.loc k.addr) linked (← m.lookup "external")
  let ctor ← ctor.initField (.loc k.addr) owned (.num 41)
  let out ← ctor.changeClass saved .publish
  return generations out k f 1 && out.actions == m.actions &&
    (← out.load (← out.member (← out.lookup "alias") "own")) == .num 41

-- Explicit destruction through one name leaves the retained slot selectable
-- through either name without a read of the object whose lifetime ended.
#guard withClass (fun m k f => do
  let p := prog {cls with dtor := none}
  let .live (.retireClass _ saved :: _) [] during :=
    selectClass p info m "alias" "C" (explicitDestruction p info m [] []) | return false
  let dead ← during.changeClass saved (.retire info.atLoc)
  let .live [.eval _, .commitClass _ retry] [] gap :=
    classPlacement p info dead "alias" "C" (.construct info "" []) [] [] | return false
  return saved == k && retry == k && dead.localOwner? "alias" == some k.id &&
    dead.classTarget? p "alias" "C" == some k && dead.classTarget? p "obj" "C" == some k &&
    ub (dead.member (← dead.lookup "alias") "own") && generations dead k f 0 &&
    generations gap k f 1 && gap.blocks.size == m.blocks.size) none

-- A distinct, eligible object with the same owner ID cannot redirect an
-- earlier reference. Popping that binding restores the old selection.
#guard withClass fun m k _ => do
  let (inner, a) ← m.enter.reserveLocal ⟨k.id, .record "C", false⟩
  let (inner, obj) ← inner.record cls.fields (some (.record "C")) (slot := some a)
  let inner ← inner.initField obj linked (← m.lookup "external")
  let inner ← inner.initField obj owned (.num 3)
  let inner := inner.onExit k.dtor obj
  return inner.classTarget? (prog cls) k.id "C" == some {k with addr := a} &&
    (inner.localOwner? "alias").isNone && (inner.classTarget? (prog cls) "alias" "C").isNone &&
    inner.leave.classTarget? (prog cls) "alias" "C" == some k

private def noOwner (m : Memory) (id : String) : Bool :=
  (m.localOwner? id).isNone && (m.classTarget? (prog cls) id "C").isNone

#guard withClass fun m k _ =>
  let dead := m.leave
  let names := [("dangling", k.addr), (k.id, k.addr)]
  return noOwner {dead with scopes := {names} :: dead.scopes} "dangling"
#guard withClass fun m k _ =>
  let names := [("past", {k.addr with index := 1})]
  return noOwner {m with scopes := {names} :: m.scopes} "past"
#guard withClass fun m _ f => do
  return noOwner (← m.bind "field" true (.loc f)) "field"
#guard withClass fun m _ _ => do
  let (m, tmp) ← m.record cls.fields (some (.record "C"))
  return noOwner (← (m.onExit "C.dtor" tmp).bind "tmp" true tmp) "tmp"
#guard withClass fun m k _ =>
  let other := prog {cls with name := "Other"}
  return m.localOwner? "alias" == some k.id && (m.classTarget? other "alias" "Other").isNone
#guard withClass fun m k _ =>
  let stripped : Memory := {m with scopes := m.scopes.map fun s => {s with exits := []}}
  return stripped.localOwner? "alias" == some k.id &&
    (stripped.classTarget? (prog cls) "alias" "C").isNone

-- These traces contain only lifetime edits. In particular no constructor
-- runs between changing the phase and cancelling a pending construction.
private def withPair (test : Memory → ClassKey → Addr → ClassKey → Addr → Except Fault Bool) :=
  withClass fun m x xField => do
    let (m, a) ← m.reserveLocal ⟨"peer", .record "C", false⟩
    let (m, obj) ← m.record cls.fields (some (.record "C")) (slot := some a)
    let m ← m.initField obj linked (← m.lookup "external")
    let m ← m.initField obj owned (.num 5)
    let .loc yField ← m.member obj "own" | return false
    let m := m.onExit x.dtor obj
    let some y := m.classSlot? (prog cls) "peer" "C" | return false
    test m x xField y yField

#guard withPair fun m x a y b => do
  let p := prog cls
  let left := Memory.runClassPath p x
  let right := Memory.runClassPath p y
  let xs := [Memory.ClassAction.reserve, .start false, .retire "x", .reserve]
  let ys := [Memory.ClassAction.reserve, .retire "y"]
  let xy ← right (← left m xs) ys
  let yx ← left (← right m ys) xs
  return [xy, yx].all fun out =>
    generations out x a 2 && generations out y b 1 && out.actions == m.actions &&
    out.phaseAt x.addr.block == some .reserved && out.phaseAt y.addr.block == some .ended &&
    missingReplacement out (.loc x.addr) == none &&
    missingReplacement out (.loc y.addr) == some "y" &&
    out.classTarget? p "alias" "C" == some x && out.classTarget? p "peer" "C" == some y

#guard withPair fun m x a y b => do
  let p := prog cls
  let out ← Memory.runClassPath p x m [.reserve, .retire "failed"]
  let same ← Memory.runClassPath p y out []
  return generations same x a 1 && generations same y b 0 &&
    (← same.load (.loc b)) == .num 5 && (← same.load (← same.lookup "external")) == .num 7 &&
    ub (same.load (.loc a)) && same.actions == m.actions

#guard withPair fun m x _ y _ => do
  let start ← Memory.runClassPath (prog cls) x m [.reserve]
  let right ← Memory.runClassPath (prog cls) y start [.reserve, .start true]
  return unsupported (Memory.runClassPath (prog cls) x right [.reserve]) &&
    unsupported (Memory.runClassPath (prog cls) x right [.publish]) &&
    unsupported (Memory.runClassPath (prog cls) y right [.start false])

-- The slot check is mandatory for each nonempty path. An empty path
-- touches no destination. Its identity behavior requires no valid key.
#guard withClass fun m x _ => do
  let stale := {x with id := "alias"}
  let same ← Memory.runClassPath (prog cls) stale m []
  let .error (.unsupported msg) := Memory.runClassPath (prog cls) stale same [.reserve] | return false
  return msg == "invalid class destination"

-- One slot does not commute with itself. Reserving and then cancelling
-- a generation is valid. Starting by cancelling a live object is not.
#guard withClass fun m x a => do
  let p := prog cls
  let dead ← Memory.runClassPath p x m [.reserve, .retire "failed"]
  return generations dead x a 1 && missingReplacement dead (.loc x.addr) == some "failed" &&
    unsupported (Memory.runClassPath p x m [.retire "failed", .reserve])

end ClassStorageTests

namespace MemoryTests

private def treeRoot : Record :=
  {name := "Root", fields := [grandchild], dtor := some "Root.dtor"}

private def treeProgram : Program := {funcs := [], records := treeRoot :: classes}

-- Enter each subobject through its actual destination. On the first pass
-- this allocates fields. A retry must reuse all their storage.
-- Omitting the innermost scalar models a premature commit continuation.
private def fillTree (m : Memory) (root external : Value) (n : Option Int) : Except Fault Memory := do
  let (m, mid) ← m.enter.beginRecord middle.fields (some grandchild.ty) treeProgram.records
    (slot := some (← slot m root grandchild))
  let (m, sub) ← m.enter.beginRecord leaf.fields (some leafTy) treeProgram.records
    (slot := some (← slot m mid child))
  let m ← m.initField sub linked external
  let m ← match n with
    | some v => m.initField sub owned (.num v)
    | none => pure m
  let m ← (m.onExit "Leaf.dtor" sub).initField mid child sub
  let m ← m.leave.initField mid owned (.num 5)
  let m ← (m.onExit "" mid).initField root grandchild mid
  return m.leave

private def addTree (m : Memory) (id alias : String) (n : Int) : Except Fault (Memory × Addr) := do
  let (m, a) ← m.reserveLocal ⟨id, .record "Root", false⟩
  let (m, root) ← m.beginRecord treeRoot.fields (some (.record "Root")) treeProgram.records
    (slot := some a)
  let m ← fillTree m root (← m.lookup "old") (some n)
  return (← (m.onExit "Root.dtor" root).bind alias true root, a)

private def withTree
    (test : Memory → ClassKey → List Nat → Addr → Addr → Addr → Except Fault Bool) : Bool :=
  expect true (do
    let m ← base.bind "old" false (.num 7)
    let m ← m.bind "new" false (.num 8)
    let (m, a) ← addTree m.enter "x" "alias" 19
    let mid ← slot m (.loc a) grandchild
    let sub ← slot m (.loc mid) child
    let field ← slot m (.loc sub) owned
    let sibling ← slot m (.loc mid) owned
    let some (key, ids) := m.nestedSlot? treeProgram "x" "Root" | return false
    unless key == ⟨a, "x", "Root", "Root.dtor"⟩ &&
        ids == [mid.block, sub.block, field.block, sibling.block] do return false
    test m key ids mid sub field)

-- A saved address still designates storage in the gap, but neither the
-- scalar nor its containing objects permit reads or writes.
#guard withTree fun m key ids mid sub field => do
  let p ← m.address (.loc field)
  let .live [.eval _, .commitClass _ saved] [] gap :=
    classPlacement treeProgram ⟨.ptr (.record "Root"), .prvalue, "tree"⟩ m "alias" "Root"
      (.construct ⟨.record "Root", .prvalue, "tree"⟩ "" []) [] [] | return false
  return saved == key && gap.treeAt? treeProgram key == some ids &&
    (key.addr.block :: ids).all (fun j => gap.blocks[j]?.join.any fun b =>
      b.phase == .reserved && b.generation == 1 && b.destructor.isNone) &&
    (← gap.address (.loc field)) == p && ub (gap.load (← gap.deref p)) &&
    ub (gap.write (.loc field) (.num 4)) && ub (gap.member (.loc mid) child.id) &&
    ub (gap.member (.loc sub) owned.id) && (← gap.load (← gap.lookup "old")) == .num 7

-- A reference to an owned subobject is not a complete placement
-- destination. Reentry from the enclosing constructor is typed and unique.
#guard withTree fun m key ids mid _ _ => do
  let alias ← m.bind "part" true (.loc mid)
  let gap ← alias.changeTree key ids .reserve
  let start ← gap.changeTree key ids (.start false)
  let begin := fun (m : Memory) =>
    m.beginRecord middle.fields (some grandchild.ty) treeProgram.records (slot := some mid)
  let (during, obj) ← begin start.enter
  return (alias.nestedTarget? treeProgram "part" "Middle").isNone && obj == .loc mid &&
    unsupported (start.enter.beginRecord leaf.fields (some leafTy) treeProgram.records
      (slot := some mid)) && unsupported (begin during)

-- Both class members can be attached and live while a deeper scalar is
-- still reserved. Checking only the direct children would accept this.
#guard withTree fun m key ids mid sub field => do
  let gap ← m.changeTree key ids .reserve
  let start ← gap.changeTree key ids (.start false)
  let incomplete ← fillTree start (.loc key.addr) (← start.lookup "new") none
  let .error (.unsupported msg) := incomplete.changeTree key ids .publish | return false
  return msg == "incomplete class member initialization" &&
    incomplete.phaseAt mid.block == some .live && incomplete.phaseAt sub.block == some .live &&
    incomplete.phaseAt field.block == some .reserved && ub (incomplete.load (.loc field))

-- Retire an interrupted attempt and reconstruct in a second generation.
-- Only the new reference binding changes. The old referent stays live.
#guard withTree fun m key ids mid sub field => do
  let p ← m.address (.loc field)
  let old ← m.member (.loc sub) linked.id
  let next ← m.lookup "new"
  let gap ← m.changeTree key ids .reserve
  let first ← gap.changeTree key ids (.start false)
  let dead ← first.changeTree key ids (.retire "tree")
  unless missingReplacement dead (.loc key.addr) == some "tree" &&
      ids.all (fun j => dead.phaseAt j == some .ended) && ub (dead.load (.loc field)) do
    return false
  let retry ← dead.changeTree key ids .reserve
  let start ← retry.changeTree key ids (.start false)
  let ready ← fillTree start (.loc key.addr) next (some 42)
  let out ← ready.changeTree key ids .publish
  return out.blocks.size == m.blocks.size && out.actions == m.actions &&
    out.treeAt? treeProgram key == some ids && (missingReplacement out (.loc key.addr)).isNone &&
    (key.addr.block :: ids).all (fun j => out.blocks[j]?.join.any fun b =>
      b.phase == .live && b.generation == 2) &&
    (← out.member (← out.lookup "alias") grandchild.id) == .loc mid &&
    (← out.member (.loc mid) child.id) == .loc sub &&
    (← out.member (.loc sub) owned.id) == .loc field &&
    (← out.load (← out.deref p)) == .num 42 && (← out.member (.loc sub) linked.id) == next &&
    (← out.load old) == .num 7 && (← out.load next) == .num 8 && ub (out.leave.deref p)

private def treeLeaf (m : Memory) (key : ClassKey) : Except Fault Value := do
  m.member (← m.member (.loc key.addr) grandchild.id) child.id

-- The two Leaf::link references deliberately share a referent outside
-- both ownership trees. Neither replacement may claim its storage.
private def withTrees (test : Memory → ClassKey → ClassKey → Value → Except Fault Bool) :=
  withTree fun m x _ _ _ _ => do
    let (m, a) ← addTree m "y" "peer" 23
    let some (y, _) := m.nestedSlot? treeProgram "y" "Root" | return false
    let shared ← m.lookup "old"
    unless x.addr.block != a.block && y.addr == a &&
        (← m.member (← treeLeaf m x) linked.id) == shared &&
        (← m.member (← treeLeaf m y) linked.id) == shared &&
        m.actions == [("Root.dtor", .loc y.addr), ("Root.dtor", .loc x.addr)] do return false
    test m x y shared

private def treeState (before after : Memory) (key : ClassKey) (generation : Nat)
    (root descendants : Phase) : Bool :=
  let check := fun (j : Nat) phase => after.blocks[j]?.join.any fun b =>
    b.generation == generation && b.phase == phase
  (before.treeAt? treeProgram key).any fun ids =>
    after.treeAt? treeProgram key == some ids && check key.addr.block root &&
      ids.all (fun j => check j descendants)

-- X begins a second generation. Y still owes its implicit destructor.
-- Both orders preserve the aliases, the external cell and the exit order.
#guard withTrees fun m x y shared => do
  let left := fun s => Memory.runTreePath treeProgram x s
    [.reserve, .start false, .retire "attempt", .reserve, .start true]
  let right := fun s => Memory.runTreePath treeProgram y s [.reserve, .retire "failed"]
  let xy ← left m >>= right
  let yx ← right m >>= left
  return [xy, yx].all fun out =>
    treeState m out x 2 .constructing .reserved && treeState m out y 1 .ended .ended &&
    out.actions == m.actions && expect (.num 7) (out.load shared) &&
    (missingReplacement out (.loc x.addr)).isNone &&
    missingReplacement out (.loc y.addr) == some "failed" &&
    out.nestedTarget? treeProgram "alias" "Root" == some x &&
    out.nestedTarget? treeProgram "peer" "Root" == some y

-- Publication succeeds in either order once both trees are initialized.
-- Read through the original leaf coordinates after both commits.
#guard withTrees fun m x y shared => do
  let a ← treeLeaf m x
  let b ← treeLeaf m y
  let rebuild := fun s k n => do
    let start ← Memory.runTreePath treeProgram k s [.reserve, .start false]
    fillTree start (.loc k.addr) shared (some n)
  let ready ← rebuild (← rebuild m x 21) y 42
  let publish := fun k s => Memory.runTreePath treeProgram k s [.publish]
  let xy ← publish x ready >>= publish y
  let yx ← publish y ready >>= publish x
  return [xy, yx].all fun out =>
    treeState m out x 1 .live .live && treeState m out y 1 .live .live &&
    out.actions == m.actions && expect (.num 7) (out.load shared) &&
    expect shared (out.member a linked.id) && expect shared (out.member b linked.id) &&
    expect (.num 21) (out.member a owned.id >>= out.load) &&
    expect (.num 42) (out.member b owned.id >>= out.load)

-- Unlike flat lifetime paths, two checked trees can fail for different
-- reasons. Sequencing reports only the first failing path.
#guard withTrees fun m x y _ => do
  let left := fun s => Memory.runTreePath treeProgram x s [.reserve, .start false, .publish]
  let right := fun s => Memory.runTreePath treeProgram y s [.publish]
  let .error (.unsupported xy) := left m >>= right | return false
  let .error (.unsupported yx) := right m >>= left | return false
  return xy == "incomplete class member initialization" && yx == "invalid class lifetime transition"

-- The same Leaf type can also be a separate, flat automatic owner.
#guard withTree fun m x _ _ sub _ => do
  let shared ← m.member (.loc sub) linked.id
  let (m, a) ← m.reserveLocal ⟨"other", leafTy, false⟩
  let (m, obj) ← buildLeaf m shared a
  let m ← m.bind "flat" true obj
  let some y := m.classSlot? treeProgram "other" "Leaf" | return false
  let field ← slot m obj owned
  let left := fun s => Memory.runTreePath treeProgram x s [.reserve, .retire "tree"]
  let right := fun s => Memory.runClassPath treeProgram y s [.reserve, .start true]
  let xy ← left m >>= right
  let yx ← right m >>= left
  return [xy, yx].all fun out =>
    treeState m out x 1 .ended .ended && out.phaseAt y.addr.block == some .constructing &&
    out.blocks[field.block]?.join.any (fun b => b.phase == .reserved && b.generation == 1 && b.zeroed) &&
    out.classTarget? treeProgram "flat" "Leaf" == some y &&
    out.nestedTarget? treeProgram "alias" "Root" == some x &&
    out.actions == m.actions && expect (.num 7) (out.load shared)

end MemoryTests

-- [except.terminate]/2. Search starts at a fresh throw. Crossing a
-- suspended exception would wrongly execute the trailing actions.
private def innerThrow : ExceptionObject := ⟨.int, .num 2⟩
private def outerThrow : ExceptionObject := ⟨.int, .num 1⟩
private def suspendedCleanup : Code :=
  [.leave, .destroy "earlier" (.num 0), .propagate outerThrow, .handler [(none, .block [])] []]

#guard escapesCleanup innerThrow suspendedCleanup
#guard !escapesCleanup innerThrow [.leave, .destroy "earlier" (.num 0)]
#guard !escapesCleanup innerThrow (.barrier :: suspendedCleanup)
#guard !escapesCleanup innerThrow (.handler [(none, .block [])] [] :: suspendedCleanup)
#guard !escapesCleanup innerThrow
  (.handler [(some ⟨"catch", .int, false⟩, .block [])] [] :: suspendedCleanup)
#guard escapesCleanup innerThrow
  (.handler [(some ⟨"miss", .bool, false⟩, .block [])] [] :: suspendedCleanup)
#guard !escapesCleanup innerThrow (.handler [(some ⟨"miss", .bool, false⟩, .block []),
  (some ⟨"catch", .int, true⟩, .block [])] [] :: suspendedCleanup)
#guard escapesCleanup innerThrow (.endCatch innerThrow :: suspendedCleanup)
