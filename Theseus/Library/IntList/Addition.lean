import Theseus.Library.IntList.Detach

/-! Pure layout of a newly allocated pair. Distinguish the apparent value
    from the root identity, and old holes from the fresh live footprint. -/
namespace Theseus.Library.IntList

structure Build where
  mem : Memory
  value : Int
  tail : Addr

namespace Build
open Logic Logic.Indexed
variable (f : Build)

def node : Node := ⟨f.mem.blocks.size,f.value⟩
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.node.root,offset), fill := .uninit, cells := ∅}

def payload (k : Nat) := if k = 0 then f.pending 0 .int else f.node.payload (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 ptrTy else f.node.link (.ptr f.tail)
def blocks (root : Block) (k : Nat) :=
  ((f.mem.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

def allocated : Memory := ⟨Object.holes (f.blocks f.node.header 2) 3,f.mem.scopes⟩

end Build

open Logic Logic.Indexed
def newNode (m : Memory) (x : Int) : Node := ⟨m.blocks.size+2,x⟩
def added (m : Memory) (xs : List Node) (x : Int) : Memory :=
  (Build.mk (Method.padded m 2) x (top xs)).allocated
def prepend (m : Memory) (s : Site) (xs : List Node) (n : Node) :=
  put m s.field (s.member (.ptr (top xs))) (.ptr n.loc)
def pushed (m : Memory) (s : Site) (xs : List Node) (x : Int) :=
  prepend (added m xs x) s xs (newNode m x)

variable {m : Memory} {xs : List Node} {x : Int} {f : Build} {j : Nat}

theorem Build.prior (lt : j < f.mem.blocks.size) : f.allocated.blocks[j]? = f.mem.blocks[j]? := by
  simp only [Build.allocated,Object.holes,Build.blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem added.expanded : (added m xs x).blocks =
    let n := newNode m x
    Object.holes ((((m.blocks.push none).push none).push
      (some n.header) |>.push (some (n.payload (.num x)))).push (some (n.link (.ptr (top xs))))) 3 := by
  have eq : (Build.mk (Method.padded m 2) x (top xs)).node = newNode m x := by
    simp [Build.node,newNode]
  unfold added Build.allocated Build.blocks Build.payload Build.pointer
  rw [eq]
  rfl

end Theseus.Library.IntList
