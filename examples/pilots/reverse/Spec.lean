import Imported
import Theseus.Behavior

namespace App
open Theseus

-- Reverse exactly the view starting at a. Sentinels on either side and all
-- unrelated storage must survive. The caller retains its allocation.
def allowed (xs : List Int) : Prop := xs.length ≤ 2147483647

def privateSlots : Nat := 5

def intArray (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  a.block ≠ 0 ∧ ∃ b : Block, m.blocks[a.block]? = some (some b) ∧
    b.ty = some .int ∧ b.elements = none ∧ a.index + xs.length ≤ b.size ∧
    ∀ j x, xs[j]? = some x → Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x

def frame (m out : Memory) (a : Addr) (len : Nat) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none) ∧
  ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, out.blocks[a.block]? = some (some {b with cells}) ∧
      ∀ j, j < a.index ∨ a.index + len ≤ j → cells[j]? = b.cells[j]?

def effects (a : Addr) (xs : List Int) (m : Memory) (ret : Value) (out : Memory) : Prop :=
  ret = .unit ∧ intArray out a xs.reverse ∧ frame m out a xs.length

def arguments (a : Addr) (xs : List Int) : Stack := [.ptr a, .num xs.length]

def callReady (m : Memory) (a : Addr) (xs : List Int) (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ intArray m a xs ∧ m.blocks.size + privateSlots ≤ 2^31 ∧
  gather order stack = (arguments a xs, vs)

def Claim (p : Program) : Prop :=
  (∃ xs, allowed xs) ∧
  (∀ xs, allowed xs → ∃ m a stack, callReady m a xs [0,1] stack []) ∧
  ∀ m a xs i k vs order stack,
    allowed xs → callReady m a xs order stack vs →
    ∃ out, effects a xs m .unit out ∧
      Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
        (.live k (.unit :: vs) out) (fun x y => RollbackTrace.observe x y = [])

end App
