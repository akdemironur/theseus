import Theseus.Logic.Invocation
import Theseus.Logic.Changes

/-! A value parameter, a quadratic integer result and three new retired
    slots. Any caller assertion stays framed, including its input cell. -/
noncomputable section
namespace Theseus.Tests.SeriesClient
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def answer (n : Nat) : Int :=
  let t := (((n+1) / 2 : Nat) : Int)
  3*t*t - 2*t

def Spec (p : Program) (key : String) : Prop :=
  ∀ {m : Memory} {n : Nat} {k : Code} {vs : Stack}
    (γ : GName) (_runtime : m.constantFloor = none) (_nz : m.blocks.size ≠ 0)
    (_bound : n ≤ 50000) (_room : m.blocks.size + 3 ≤ 2^31)
    (_phase : Object.Ordinary k) (R : Assertion),
    Invocation γ p key [.num n] m R k vs
      (fun ex out ev => iprop(⌜ex = .value (.num (answer n)) ∧ ev = [] ∧
        Changes m out 3 (fun _ => False)⌝ ∗ R))

end Theseus.Tests.SeriesClient
