import Theseus.Terminal.QueryBridge

/-! A concrete normal execution can contradict the return clause of a
    generated query. The statement and argument layout come from Spec. -/
namespace Theseus.Terminal.Refutation

private def preamble := "import Spec
import Theseus.Framework.ScalarWitness
import Theseus.Behavior
import Theseus.Framework.Playback

namespace Regression
open Theseus

private theorem pathRun {p : Program} {s t : State} {o : Outcome}
    (path : Reaches p .all s t) (done : Final t o) :
    ∃ ρ, Behavior.Run p s ρ ∧ ∀ i, Reaches p .all (ρ i) t := by
  induction path with
  | refl =>
    exact ⟨fun _ => _, ⟨rfl, fun _ => .inr ⟨fun ⟨_, h⟩ => final_no_step done h, rfl⟩⟩,
      fun _ => .refl⟩
  | @cons s t u step path ih =>
    obtain ⟨ρ, run, suffix⟩ := ih done
    let trace : Nat → State := fun i => Nat.casesOn i s ρ
    refine ⟨trace, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact .inl (show Step p .all s (ρ 0) from run.1.symm ▸ step)
      | succ n => exact run.2 n
    · intro i
      cases i with
      | zero => exact .cons step path
      | succ n => exact suffix n

theorem agrees {p : Program} {s : State} {actual expected : Int}
    {out : Memory} {allow : State → State → Prop}
    (path : Reaches p .all s (.final (.normal actual)))
    (claim : Behavior.MustReach p s (.live [] [.num expected] out) allow) :
    actual = expected := by
  obtain ⟨ρ, run, suffix⟩ := pathRun path .done
  obtain ⟨n, hn, _⟩ := claim.2 ρ run
  have steps := suffix n
  rw [hn] at steps
  cases steps with
  | cons step tail =>
    cases step
    change Reaches p .all (.final (.normal expected)) (.final (.normal actual)) at tail
    cases tail with
    | refl => rfl
    | cons step _ => cases step

end Regression

namespace App
open Theseus Framework.Buffer.Scalar

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

"

/-- The step budget affects only the proof. All witness data come from Spec. -/
def proof (fuel : Nat) (keyed : Bool := true) : String :=
  preamble ++ s!"def entry : State :=
  .live [.invoke ⟨.int, .prvalue, \"regression\"⟩ symbol {QueryBridge.invocationOrder keyed}]
    (arguments Witness.base input queryKey).reverse (Witness.caller input)

theorem Audit.expected : objective input queryKey = expectedValue := by decide

theorem Audit.trace : Reaches program .all entry (.final (.normal observedValue)) := by
  apply Framework.Playback.witness {fuel}
  decide +kernel

theorem result : Claim program := by
  have valid : allowed input queryKey := by unfold allowed; decide
  have unequal : observedValue ≠ (expectedValue : Int) := by decide
  have ready : callReady (Witness.caller input) Witness.base input queryKey {QueryBridge.invocationOrder keyed}
      (arguments Witness.base input queryKey).reverse [] :=
    ⟨rfl, by decide, Witness.live _, by decide, rfl⟩
  refine ⟨?_, valid, Audit.expected, unequal, _, _, _, ready, Audit.trace⟩
  intro promised
  obtain ⟨_, _, _, _, run⟩ := promised.2.2 _ _ _ _ ⟨.int, .prvalue, \"regression\"⟩
    [] _ _ _ valid ready
  have mismatch := Regression.agrees Audit.trace run
  rw [Audit.expected] at mismatch
  exact unequal mismatch

end App
"

end Theseus.Terminal.Refutation
