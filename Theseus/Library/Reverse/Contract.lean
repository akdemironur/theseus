import Theseus.Logic.Slice

/-! Open contract for a direct, two-argument reverse call. Neither the
implementation nor a particular translation is imported here. -/
noncomputable section
namespace Theseus.Library.Reverse
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def cost (n : Nat) := 3 + n / 2

structure Restored (m out : Memory) (a : Addr) (n : Nat) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + cost n
  other : ∀ j : Nat, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?
  retired : ∀ j : Nat, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  buffer : ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, out.blocks[a.block]? = some (some {b with cells})

def Spec (p : Program) (fn : String) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → xs.length ≤ 2147483647 → m.blocks.size + cost xs.length ≤ 2^31 →
    Expression γ p (.call i fn [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Restored m out a xs.length⌝ ∗
        slice γ a g xs.reverse))

end Theseus.Library.Reverse
