import Theseus.Library.Ring.IteratorContract

/-! Both nonempty queries lend the returned element of the logical
window. The caller cannot recover the span without returning that
ticket. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

inductive End
  | front
  | back

namespace End

def name : End → String
  | .front => "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE5frontEv"
  | .back => "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE4backEv"

def index (count : Nat) : End → Nat
  | .front => 0
  | .back => count - 1

def cost : End → Nat
  | .front => 18
  | .back => 20

def events (m : Memory) : End → Logic.Word
  | .front => [.adopted ⟨⟨m.blocks.size+14,0⟩,0,""⟩]
  | .back => [.adopted ⟨⟨m.blocks.size+16,0⟩,0,""⟩]

theorem valid {count : Nat} (e : End) (positive : 0 < count) : e.index count < count := by
  cases e <;> simp only [index] <;> omega

end End

def BorrowEnd (p : Program) (V : View) (side : End) : Prop :=
  ∀ s n (xs : List Int) x γ m k vs, V.live s n m → xs[side.index xs.length]? = some x →
    Object.Ordinary k → m.blocks.size + side.cost ≤ 2^31 →
    Invocation γ p side.name [.ptr s.loc] m (V.own s n γ xs) k vs
      (fun e out ev => iprop(∃ d : Addr, ⌜e = .value (.loc d) ∧ ev = side.events m ∧
        V.live s n out ∧ Changes m out side.cost (fun _ => False) ∧
        ∃ t, t < n ∧ d = advance s.base t⌝ ∗ V.loan s n γ xs d x))

end Theseus.Library.Ring
