import Theseus.Logic.ManySpec

/-! A symbolic caller and the two live scalar slots of the loop.
The caller's other blocks, names, owned slots and cleanup obligations
are parameters. Only the freshly appended count is retired on exit. -/
namespace Theseus.Logic.ManyProof

structure Locations where
  test : String
  zero : String
  call : String
  arg : String
  dec : String
  count : String
  ret : String
  deriving Inhabited

/-- Parameters read from the translation. A direct function with signature
`int (int&, int)` and two distinct parameter IDs. Only the called function's
name is used, never its implementation. -/
structure Source where
  fn : String
  callee : String
  xid : String
  cid : String
  loc : Locations
  direct : isVirtual fn = false
  plain : xid ≠ "this"
  different : xid ≠ cid

structure Caller (d : Source) where
  m : Memory
  a : Addr
  b : Block
  n : Int
  count : Int
  has : HasInt m a b n
  canonical : b.cells = (∅ : Std.TreeMap Nat Value).insert 0 (.num n)
  room : m.blocks.size < 2^31
  start : Fits n
  nonneg : 0 ≤ count
  bound : count ≤ 2147483647

def countBlock (r : Int) : Block :=
  { storage := .auto, ty := some .int, size := 1, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num r) }

namespace Caller
variable {d : Source} (f : Caller d)

def c : Addr := ⟨f.m.blocks.size,0⟩

def params : Scope :=
  { names := [(d.cid,f.c),(d.xid,f.a)], owned := [f.c.block] }

def cell (z : Int) : Block :=
  { f.b with cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num z) }

/-- Memory at the loop head. `z` names the referent value and `r` the
private by-value parameter. -/
def atLoop (z r : Int) : Memory :=
  ⟨(putInt f.m f.a f.b z).blocks.push (some (countBlock r)), {} :: f.params :: f.m.scopes⟩

theorem within : f.a.block < f.m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp f.has.present).choose

theorem capacity : f.m.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt f.within)

theorem put_cell (z : Int) :
    putInt f.m f.a f.b z =
      {f.m with blocks := f.m.blocks.setIfInBounds f.a.block (some (f.cell z))} := by
  simp only [putInt, cell, f.canonical]
  rfl

theorem original : putInt f.m f.a f.b f.n = f.m := by
  have eq : f.cell f.n = f.b := by
    unfold cell
    rw [← f.canonical]
  rw [f.put_cell, eq]
  have same : f.m.blocks.setIfInBounds f.a.block (some f.b) = f.m.blocks := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_setIfInBounds]
    split
    · subst i
      rw [ite_eq_left f.within, f.has.present]
    · rfl
  rw [same]

theorem put_size (z : Int) : (putInt f.m f.a f.b z).blocks.size = f.m.blocks.size := by
  simp [putInt]

theorem live_x (z r : Int) : HasInt (f.atLoop z r) f.a (f.cell z) z := by
  refine ⟨f.has.nz, f.has.idx, ?_, f.has.ty, f.has.size, f.has.live, f.has.scalar, ?_, ?_⟩
  · unfold atLoop
    rw [f.put_cell]
    simp only [Array.getElem?_push, Array.size_setIfInBounds, ite_eq_right (Nat.ne_of_lt f.within),
      Array.getElem?_setIfInBounds, ite_eq_left f.within, ↓reduceIte]
  · exact Std.TreeMap.getD_insert_self
  · exact f.has.runtime

theorem live_count (z r : Int) : HasInt (f.atLoop z r) f.c (countBlock r) r := by
  refine ⟨f.capacity, rfl, ?_, rfl, rfl, rfl, rfl, Std.TreeMap.getD_insert_self, f.has.runtime⟩
  simp only [atLoop, c, Array.getElem?_push, put_size, ↓reduceIte]

theorem advance_x (z r z' : Int) :
    putInt (f.atLoop z r).enter f.a (f.cell z) z' = (f.atLoop z' r).enter := by
  have within : f.a.block < (putInt f.m f.a f.b z).blocks.size := by
    rw [f.put_size]
    exact f.within
  have push {v w : Option Block} :
      ((putInt f.m f.a f.b z).blocks.push v).setIfInBounds f.a.block w =
        ((putInt f.m f.a f.b z).blocks.setIfInBounds f.a.block w).push v := by
    have hl : f.a.block < ((putInt f.m f.a f.b z).blocks.push v).size := by
      rw [Array.size_push]
      omega
    simp only [Array.setIfInBounds, hl, Array.set_push, within, ↓reduceDIte]
  unfold Memory.enter atLoop
  unfold putInt
  unfold putInt at push
  simp only [push, Array.setIfInBounds_setIfInBounds]
  simp only [cell, f.canonical]
  rfl

theorem advance_count (z r r' : Int) :
    putInt (f.atLoop z r).enter f.c (countBlock r) r' = (f.atLoop z r').enter := by
  have replace {v w : Option Block} :
      ((putInt f.m f.a f.b z).blocks.push v).setIfInBounds f.c.block w =
        (putInt f.m f.a f.b z).blocks.push w := by
    simp [Array.setIfInBounds, c, Array.set_push, f.put_size]
  unfold Memory.enter atLoop
  rw [putInt, replace]
  rfl

theorem retire_count (z r : Int) : (f.atLoop z r).leave.leave = manyOut f.m f.a f.b z := by
  let ar := (putInt f.m f.a f.b z).blocks
  have heq : ar.size = f.c.block := f.put_size z
  have retire : Memory.retire (ar.push (some (countBlock r))).size
      (ar.push (some (countBlock r))) f.c.block = ar.push none := by
    rw [Array.size_push, Memory.retire]
    simp only [Array.getElem?_push, ← heq, ↓reduceIte]
    change (ar.push (some (countBlock r))).setIfInBounds ar.size none = ar.push none
    simp [Array.setIfInBounds, Array.set_push]
  change (Memory.leave ⟨ar.push (some (countBlock r)),f.params :: f.m.scopes⟩) = _
  have present : (ar.push (some (countBlock r)))[f.c.block]? = some (some (countBlock r)) := by
    rw [Array.getElem?_push, heq, ite_eq_left rfl]
  simp only [Memory.leave, params, List.foldl_cons, List.foldl_nil, present]
  exact congrArg (fun bs => Memory.mk bs f.m.scopes) retire

end Caller
end Theseus.Logic.ManyProof
