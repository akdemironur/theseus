import Imported
import Theseus.Behavior

namespace App
open Theseus

-- Search a sorted sequence. findIdx returns xs.length when every value is smaller.
def allowed (xs : List Int) (_ : Int) : Prop :=
  xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)

def objective (xs : List Int) (key : Int) : Nat :=
  xs.findIdx (fun x => decide (key ≤ x))

def effects (xs : List Int) (key : Int) (before : Memory) (ret : Value) (after : Memory) : Prop :=
  ret = .num (objective xs key) ∧ after.scopes = before.scopes ∧
  ∀ j, j < before.blocks.size → after.blocks[j]? = before.blocks[j]?

-- Call layout and lifetime accounting. The parameters, lo, hi and mid retire.
def privateSlots : Nat := 6
def arguments (a : Addr) (xs : List Int) (key : Int) : Stack :=
  [.ptr a, .num xs.length, .num key]

-- An empty view needs no live cells and may start at null.
def intArray (a : Addr) (xs : List Int) (m : Memory) : Prop :=
  ∀ (j : Nat) (x : Int), xs[j]? = some x →
    ∃ b : Block, a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧
      a.index + j < b.size ∧ b.ty = some .int ∧
      Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x ∧ b.elements = none

def callReady (m : Memory) (a : Addr) (xs : List Int) (key : Int)
    (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ a.block < m.blocks.size ∧ intArray a xs m ∧
  m.blocks.size + privateSlots ≤ 2^31 ∧ gather order stack = (arguments a xs key, vs)

def retired (m out : Memory) : Prop :=
  out.blocks.size = m.blocks.size + privateSlots ∧
  ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none

def Claim (p : Program) : Prop :=
  (∃ xs key, allowed xs key) ∧
  (∀ xs key, allowed xs key → ∃ m a stack, callReady m a xs key [0, 1, 2] stack []) ∧
  ∀ m a xs key (i : Info) (k : Code) vs order stack,
    allowed xs key → callReady m a xs key order stack vs →
    let answer : Int := objective xs key
    (-2147483648 : Int) ≤ answer ∧ answer ≤ 2147483647 ∧
    ∃ out, effects xs key m (.num answer) out ∧ retired m out ∧
      Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
        (.live k (.num answer :: vs) out) (fun x y => RollbackTrace.observe x y = [])

end App
