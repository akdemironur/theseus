import Imported
import Theseus.Behavior

namespace App
open Theseus

-- src and dst name positions in the same array. The intervals may overlap.
def allowed (xs : List Int) (src dst n : Nat) : Prop :=
  xs.length ≤ 2147483647 ∧ src + n ≤ xs.length ∧ dst + n ≤ xs.length

-- Read every source value from the entry snapshot, even on a right shift.
def copied (xs : List Int) (src dst n : Nat) (ys : List Int) : Prop :=
  ys.length = xs.length ∧ ∀ j, j < xs.length →
    ys[j]? = if dst ≤ j ∧ j < dst + n then xs[src + (j - dst)]? else xs[j]?

-- Storage and call setup.
def intArray (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  a.block ≠ 0 ∧ ∃ b : Block, m.blocks[a.block]? = some (some b) ∧
    b.ty = some .int ∧ b.elements = none ∧ a.index + xs.length ≤ b.size ∧
    ∀ j x, xs[j]? = some x → Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x

def privateSlots : Nat := 5

def frame (m out : Memory) (a : Addr) (len : Nat) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none) ∧
  ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, out.blocks[a.block]? = some (some {b with cells}) ∧
      ∀ j, j < a.index ∨ a.index + len ≤ j → cells[j]? = b.cells[j]?

def arguments (a : Addr) (src dst n : Nat) : Stack :=
  [.ptr a, .num src, .num dst, .num n]

def callReady (m : Memory) (a : Addr) (xs : List Int) (src dst n : Nat)
    (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ a.block < m.blocks.size ∧ intArray m a xs ∧
  m.blocks.size + privateSlots ≤ 2^31 ∧ gather order stack = (arguments a src dst n, vs)

def Claim (p : Program) : Prop :=
  (∃ xs src dst n, allowed xs src dst n) ∧
  (∀ xs src dst n, allowed xs src dst n →
    ∃ m a stack, callReady m a xs src dst n [0,1,2,3] stack []) ∧
  ∀ m a xs src dst n i k vs order stack,
    allowed xs src dst n → callReady m a xs src dst n order stack vs →
    ∃ out ys, copied xs src dst n ys ∧ intArray out a ys ∧ frame m out a xs.length ∧
      Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
        (.live k (.unit :: vs) out) (fun x y => RollbackTrace.observe x y = [])

end App
