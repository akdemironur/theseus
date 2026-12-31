import Imported
import Theseus.Behavior

namespace App
open Theseus

-- Both views have n live integers. Identical views must agree at entry.
def allowed (xs ys : List Int) (same : Bool) : Prop :=
  xs.length = ys.length ∧ xs.length ≤ 2147483647 ∧ (same → xs = ys)

def compatible (src dst : Addr) (n : Nat) (same : Bool) : Prop :=
  if same then src = dst
  else src.block ≠ dst.block ∨ src.index + n ≤ dst.index ∨ dst.index + n ≤ src.index

-- Copy the entry values of src into dst. Keep src and every cell outside dst.
def privateSlots : Nat := 3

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

def effects (src dst : Addr) (xs : List Int) (m : Memory) (ret : Value) (out : Memory) : Prop :=
  ret = .unit ∧ intArray out dst xs ∧ intArray out src xs ∧ frame m out dst xs.length

-- The C++ parameters are dst, src, n.
def arguments (src dst : Addr) (n : Nat) : Stack := [.ptr dst, .ptr src, .num n]

def callReady (m : Memory) (src dst : Addr) (xs ys : List Int) (same : Bool)
    (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ intArray m src xs ∧ intArray m dst ys ∧
  compatible src dst xs.length same ∧ m.blocks.size + privateSlots ≤ 2^31 ∧
  gather order stack = (arguments src dst xs.length, vs)

def Claim (p : Program) : Prop :=
  (∃ xs ys same, allowed xs ys same) ∧
  (∀ xs ys same, allowed xs ys same →
    ∃ m src dst stack, callReady m src dst xs ys same [0,1,2] stack []) ∧
  ∀ m src dst xs ys same i k vs order stack,
    allowed xs ys same → callReady m src dst xs ys same order stack vs →
    ∃ out, effects src dst xs m .unit out ∧
      Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
        (.live k (.unit :: vs) out) (fun x y => RollbackTrace.observe x y = [])

end App
