import Theseus.Logic.Slice

/-! Physical contracts for fresh dynamic int storage. Reclamation checks
the whole allocation including its kind, independently of its contents.
A live, indeterminate int is a writable slot with no initialized value. -/

namespace Theseus.Library.Dynamic
open Logic Logic.Indexed

def addr (m : Memory) : Addr := ⟨m.blocks.size,0⟩
def install (m : Memory) (b : Block) := {m with blocks := m.blocks.push (some b)}
def released (m : Memory) (j : Nat) := {m with blocks := m.blocks.setIfInBounds j none}

/-- A scalar dynamic block can be released without recursive teardown.
No secondary whole-array view or destructor action is outstanding. -/
structure Plain (b : Block) : Prop where
  live : b.phase = .live
  scalar : b.scalarPrefix = none
  elements : b.elements = none
  fields : b.fields = []
  pending : b.pending = none
  whole : b.whole = none
  destructor : b.destructor = none
  root : b.derivedRoot = none

/-- The active scope cannot already own the next fresh block.
Publishing an initialized dynamic array removes its rollback entry. -/
def Scoped (m : Memory) := ∃ s rest, m.scopes = s :: rest ∧ m.blocks.size ∉ s.owned

def Contents (m : Memory) (j : Nat) (b : Block) (n : Nat) : Option (List Int) → Prop
  | some xs => xs.length = n ∧
      ∀ i x, xs[i]? = some x → Slot m ⟨j,i⟩ b 0 .int .live (.num x)
  | none => ∀ i, i < n → Slot m ⟨j,i⟩ b 0 .int .live .uninit

structure Allocated (m out : Memory) (arr : Bool) (n : Nat) (xs : Option (List Int)) : Prop where
  scopes : out.scopes = m.scopes
  runtime : out.constantFloor = none
  storage : ∃ b, out.blocks = m.blocks.push (some b) ∧
    Allocation out m.blocks.size b (.dynamic arr) .int n ∧ Plain b ∧
    Contents out m.blocks.size b n xs

variable {m out : Memory} {arr : Bool} {j n : Nat} {b : Block} {xs : Option (List Int)}

theorem Plain.update (h : Plain b) (cells : Std.TreeMap Nat Value) :
    Plain {b with cells} :=
  ⟨h.live,h.scalar,h.elements,h.fields,h.pending,h.whole,h.destructor,h.root⟩

theorem Plain.expire (h : Plain b) (present : m.blocks[j]? = some (some b)) :
    m.expire j = released m j := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  unfold Memory.expire released
  cases size : m.blocks.size with
  | zero => omega
  | succ k =>
    rw [Memory.retire,present]
    simp [h.whole,h.pending,h.elements,h.fields]

theorem installed (m : Memory) (b : Block) :
    (install m b).blocks[m.blocks.size]? = some (some b) := by
  simp [install]

namespace Allocated

theorem size (h : Allocated m out arr n xs) : out.blocks.size = m.blocks.size + 1 := by
  obtain ⟨_,eq,_⟩ := h.storage
  simp [eq]

theorem prior (h : Allocated m out arr n xs) (k : Nat) (lt : k < m.blocks.size) :
    out.blocks[k]? = m.blocks[k]? := by
  obtain ⟨_,eq,_⟩ := h.storage
  simp [eq,Array.getElem?_push,Nat.ne_of_lt lt]

theorem preserve (h : Allocated m out arr n xs) (k : Nat) (b : Block)
    (atBlock : m.blocks[k]? = some (some b)) : out.blocks[k]? = some (some b) :=
  (h.prior k (Array.getElem?_eq_some_iff.mp atBlock).choose).trans atBlock

theorem range (h : Allocated m out arr n xs) : Range out (addr m) n := by
  obtain ⟨b,_,a,plain,_⟩ := h.storage
  exact ⟨a.nz,⟨b,a.present,a.ty,plain.elements,by simp [addr,a.extent]⟩,h.runtime⟩

theorem end_pointer (h : Allocated m out arr n xs) :
    out.load (.loc (advance (addr m) n)) = .error (.ub "out-of-bounds access") := by
  obtain ⟨_,_,a,_,_⟩ := h.storage
  exact past_end a.nz a.present (by simp [addr,a.extent])

end Allocated

theorem released_at (present : m.blocks[j]? = some (some b)) :
    (released m j).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  simp [released,lt]

theorem released_other (m : Memory) {k : Nat} (ne : k ≠ j) :
    (released m j).blocks[k]? = m.blocks[k]? := by
  simp [released,Ne.symm ne]

theorem released_size (m : Memory) (j : Nat) :
    (released m j).blocks.size = m.blocks.size := by simp [released]

theorem released_stale (nz : j ≠ 0) (present : m.blocks[j]? = some (some b)) (i : Nat) :
    (released m j).load (.loc ⟨j,i⟩) = .error (.ub "object outside its lifetime") := by
  simp [Memory.load,Memory.element,Memory.storageAt,released_at present,nz]

end Theseus.Library.Dynamic
