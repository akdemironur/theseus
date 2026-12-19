import Theseus.Memory

/-! Public interface to the move-only owner. A member need not immediately
follow the root in the store. Argument evaluation may allocate between
reservation of the destination and construction of its member. -/

namespace Theseus.Library.Unique

def cls := "UniqueInt"
def ty := Ty.record cls
def emptyName := "_ZN9UniqueIntC1Ev"
def adoptName := "_ZN9UniqueIntC1EPi"
def moveName := "_ZN9UniqueIntC1EOS_"
def assignName := "_ZN9UniqueIntaSEOS_"
def getName := "_ZNK9UniqueInt3getEv"
def releaseName := "_ZN9UniqueInt7releaseEv"
def resetName := "_ZN9UniqueInt5resetEPi"
def dtorName := "_ZN9UniqueIntD1Ev"

structure Site where
  id : String
  root : Nat
  member : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.field (s : Site) : Addr := ⟨s.member,0⟩
def Site.ownsBlock (s : Site) (j : Nat) := j = s.root ∨ j = s.member

abbrev Point := Option Nat

def ptr : Point → Value
  | none => .ptr .null
  | some j => .ptr ⟨j,0⟩

/-- Public footprint of an invocation. The frame includes all generations
of untouched storage. Written objects retain their identity and layout.
The one optional disposal is distinct from local call-frame cleanup. -/
structure Post (m out : Memory) (cost : Nat) (write : Nat → Prop) (disposed : Point) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + cost
  other : ∀ j : Nat, j < m.blocks.size → ¬ write j → disposed ≠ some j →
    out.blocks[j]? = m.blocks[j]?
  retired : ∀ j : Nat, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  freed : ∀ j : Nat, disposed = some j → out.blocks[j]? = some none
  changed : ∀ (j : Nat) b, write j → m.blocks[j]? = some (some b) →
    ∃ cells, out.blocks[j]? = some (some {b with cells})

/-- Destruction retires both storage blocks of the automatic object
and its optional target. The private receiver also leaves one hole. -/
structure Destroyed (s : Site) (q : Point) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  runtime : out.constantFloor = none
  size : out.blocks.size = m.blocks.size + 1
  retired : out.blocks[m.blocks.size]? = some none
  expired : ∀ j : Nat, s.ownsBlock j ∨ q = some j → out.blocks[j]? = some none
  other : ∀ j : Nat, j < m.blocks.size → ¬ (s.ownsBlock j ∨ q = some j) →
    out.blocks[j]? = m.blocks[j]?

end Theseus.Library.Unique
