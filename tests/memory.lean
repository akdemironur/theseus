import Theseus.Memory

open Theseus

#print axioms Memory.reference_alias
#print axioms Memory.load_write
#print axioms Memory.pointer_roundtrip
#print axioms Memory.pointer_roundtrip_as
#print axioms Memory.unspecifiedEq_symm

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
