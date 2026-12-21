import Theseus.Framework.MutableBridge
import Flag
import Reverse
import tests.framework.KernelDeps

/-! Downstream clients of the earlier two-argument interface. This file
    is outside the provider dependency graph. -/
noncomputable section
namespace Demo.Consumer
open Theseus Framework Framework.Buffer Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def colors (xs : List Int) := xs.length ≤ 2147483647 ∧ ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 2

theorem ordered : Buffer.Contract Flag.program "_Z10dutch_flagPii" colors (fun _ => 6) arranged :=
  Mutable.Contract.ordered Flag.correct (fun _ _ => rfl)

theorem reversed : Buffer.Contract Transfer.program "_Z7reversePii"
    (fun xs => xs.length ≤ 2147483647) (fun _ => 5) List.reverse :=
  Mutable.Contract.determined Transfer.Reverse.correct (fun _ _ => rfl)

theorem sortPrefix (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs tail : List Int)
    (info : Info) (data count : Expr)
    (ptr : Eval Flag.program data m (.ptr a) m) (len : Eval Flag.program count m (.num xs.length) m)
    (range : Range m a (xs ++ tail).length) (ok : colors xs)
    (room : m.blocks.size + 6 ≤ 2^31) :
    Expression γ Flag.program (.call info "_Z10dutch_flagPii" [data,count]) m (slice γ a g (xs ++ tail))
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Footprint m out a 6⌝ ∗
        slice γ a g (arranged xs ++ tail))) :=
  ordered.onPrefix (fun _ _ => List.length_mergeSort _) γ m a g xs tail info data count ptr len range ok room

open Lean Theseus.Tests
run_meta do
  let env ← getEnv
  let block := [`Theseus.Library, `Theseus.Applications, `Theseus.run, `Lean.ofReduceBool,
                `Lean.ofReduceNat, `Lean.trustCompiler, ``Buffer.implement]
  checkPass env [``sortPrefix] (``Transfer.program :: block)
    [``Flag.program, ``Flag.correct, ``ordered, ``Mutable.Contract.ordered, ``arranged_unique,
     ``Mutable.Contract.project, ``Buffer.Contract.onPrefix, ``slice.split, ``slice.join]
  checkPass env [``reversed] (``Flag.program :: block)
    [``Transfer.program, ``Transfer.Reverse.correct, ``Mutable.Contract.project, ``Mutable.Contract.determined]
  for root in [``ordered, ``reversed, ``sortPrefix] do
    let axioms ← collectAxioms root
    let approved := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.size == approved.length && approved.all axioms.contains do
      throwError "{root} unexpected axioms {axioms}"
    logInfo s!"{root} checked downstream projection and axioms {axioms.toList}"
end Demo.Consumer
