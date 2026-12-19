import Theseus.Library.IntList.Access

/-! End scalar members in reverse order while retaining their storage.
Only the complete node's end instruction releases all three blocks. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

def erase (m : Memory) (n : Node) : Memory :=
  {m with blocks := ((m.blocks.setIfInBounds n.root none).setIfInBounds
     n.data.block none).setIfInBounds n.next.block none}

def replace (m : Memory) (j : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some b)}

def ended (b : Block) := {b with phase := Phase.ended}

variable {p : Program} {m : Memory} {n : Node} {a : Addr} {k : Code} {vs : Stack}
  {j : Nat} {t : Ty} {v : Value} {offset root : Nat}

@[simp] theorem erase.size : (erase m n).blocks.size = m.blocks.size := by simp [erase]

theorem erase.dead (bound : n.root+2 < m.blocks.size) (inside : n.owns j) :
    (erase m n).blocks[j]? = some none := by
  unfold Node.owns at inside
  have eq : j = n.root ∨ j = n.root + 1 ∨ j = n.root + 2 := by omega
  rcases eq with rfl|rfl|rfl <;>
    simp [erase,Node.data,Node.next,bound,show n.root+1 < m.blocks.size by omega,
      show n.root < m.blocks.size by omega]

theorem erase.other (outside : ¬n.owns j) : (erase m n).blocks[j]? = m.blocks[j]? := by
  unfold Node.owns at outside
  simp [erase,Node.data,Node.next,show n.root+2 ≠ j by omega,
    show n.root+1 ≠ j by omega,show n.root ≠ j by omega]

theorem destroy_member (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some (memberBlock root offset t v)))
    (scalar : Memory.scalarElement t = true) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live k vs (replace m a.block (ended (memberBlock root offset t v)))) := by
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,present,memberBlock]
  have ok : m.implicitDestruction (.loc a) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,present,nz,↓reduceIte,
      Bind.bind,Except.bind]
    cases t <;> first | rfl | cases scalar
  refine To.step (u := .live (.destroyMembers (.loc a) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,present]
  refine To.step (u := .live (.endObject (.loc a) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc a) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,present]; rfl
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc a))] = _
  simp only [Memory.finishDestruction,present]
  rfl

def Node.dying (n : Node) : Block := {n.header with phase := .destroying}

private theorem retire_member {bs : Array (Option Block)} {fuel : Nat}
    (h : bs[j]? = some (some (ended (memberBlock root offset t v)))) :
    Memory.retire (fuel+1) bs j = bs.setIfInBounds j none := by
  rw [Memory.retire,h]
  rfl

private theorem retire_root (fuel : Nat) (h : m.blocks[n.root]? = some (some n.dying)) :
    Memory.retire (fuel+1) m.blocks n.root =
      Memory.retire fuel (Memory.retire fuel (m.blocks.setIfInBounds n.root none)
        n.data.block) n.next.block := by
  rw [Memory.retire,h]
  rfl

theorem release_node {x y : Value} (header : m.blocks[n.root]? = some (some n.dying))
    (data : m.blocks[n.data.block]? = some (some (ended (n.payload x))))
    (next : m.blocks[n.next.block]? = some (some (ended (n.link y)))) :
    m.finishDestruction (.loc n.loc) = erase m n := by
  simp only [Memory.finishDestruction,Node.loc,header]
  change Memory.mk (Memory.retire m.blocks.size m.blocks n.root) m.scopes = _
  have bound : n.root+2 < m.blocks.size := (Array.getElem?_eq_some_iff.mp next).choose
  obtain ⟨fuel,size⟩ : ∃ fuel, m.blocks.size = fuel+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,retire_root _ header]
  have first : (m.blocks.setIfInBounds n.root none)[n.data.block]? =
      some (some (ended (n.payload x))) := by simp [data,Node.data] at *
  have second : ((m.blocks.setIfInBounds n.root none).setIfInBounds n.data.block none)[n.next.block]? =
      some (some (ended (n.link y))) := by simp [next,Node.data,Node.next] at *
  rw [retire_member first,retire_member second]
  rfl

theorem erase.replace (inside : n.owns j) (b : Block) : erase (replace m j b) n = erase m n := by
  unfold erase IntList.replace
  congr 1
  apply Array.ext_getElem?
  intro i
  unfold Node.owns at inside
  simp only [Node.data,Node.next,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | omega)))

end Theseus.Library.IntList
