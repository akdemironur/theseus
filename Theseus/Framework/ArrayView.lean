import Theseus.Behavior

/-! The same two ordinary declarations are included in each review that
needs them. Keep them independent of proof libraries. -/
namespace Theseus.Framework.Buffer.Direct

def intArray (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  a.block ≠ 0 ∧ ∃ b : Block, m.blocks[a.block]? = some (some b) ∧
    b.ty = some .int ∧ b.elements = none ∧ a.index + xs.length ≤ b.size ∧
    ∀ j x, xs[j]? = some x → Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x

variable (privateSlots : Nat)

def frame (m out : Memory) (a : Addr) (len : Nat) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none) ∧
  ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, out.blocks[a.block]? = some (some {b with cells}) ∧
      ∀ j, j < a.index ∨ a.index + len ≤ j → cells[j]? = b.cells[j]?

end Theseus.Framework.Buffer.Direct
