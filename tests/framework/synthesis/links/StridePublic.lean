import Theseus.Logic.Invocation
import Theseus.Logic.Changes

/-! A two-reference scalar call. No loop proof or particular caller appears
    in the public contract. Both references must denote live integers and
    the same tickets come back after updating only the cursor. -/
noncomputable section
namespace Theseus.Tests.StrideClient
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def answer (x limit : Int) : Int := x + 3 * (((limit - x).toNat + 2) / 3 : Nat)

def holdings (γ : GName) (a b : Addr) (g h : Nat) (x limit : Int) : Assertion :=
  iprop(integer γ a g x ∗ integer γ b h limit)

def Spec (p : Program) (fn : String) : Prop :=
  ∀ {γ : GName} {m : Memory} {k : Code} {vs : Stack}
      {a b : Addr} {g h : Nat} {x limit : Int},
    Fits x → Fits limit → limit ≤ 2147483645 → a.block ≠ b.block →
    m.blocks.size ≤ 2^31 → Object.Ordinary k →
    Invocation γ p fn [.loc a,.loc b] m (holdings γ a b g h x limit) k vs
      (fun e out ev => iprop(⌜e = .value (.num (answer x limit)) ∧ ev = [] ∧
        Changes m out 0 (· = a.block)⌝ ∗ holdings γ a b g h (answer x limit) limit))

end Theseus.Tests.StrideClient
