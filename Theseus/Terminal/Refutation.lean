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

/-- Only integer literals and a list of integer literals come from discovery.
    Lean checks the trace, domain, call premises and disagreement separately. -/
def proof (xs : List Int) (key : Int) (expected : Nat) (observed : Int) (fuel : Nat) : String :=
  preamble ++ s!"def input : List Int := {xs}
def queryKey : Int := {key}

def entry : State :=
  .live [.invoke ⟨.int, .prvalue, \"regression\"⟩ symbol [0, 1, 2]]
    (arguments Witness.base input queryKey).reverse (Witness.caller input)

theorem Audit.expected : objective input queryKey = {expected} := by decide

theorem Audit.trace : Reaches program .all entry (.final (.normal ({observed}))) := by
  apply Framework.Playback.witness {fuel}
  decide +kernel

theorem result : Claim program := by
  intro promised
  have ready : callReady (Witness.caller input) Witness.base input queryKey [0, 1, 2]
      (arguments Witness.base input queryKey).reverse [] :=
    ⟨rfl, by decide, Witness.live _, by decide, rfl⟩
  obtain ⟨_, _, _, _, run⟩ := promised.2.2 _ _ _ _ ⟨.int, .prvalue, \"regression\"⟩
    [] _ _ _ (by unfold allowed; decide) ready
  have mismatch := Regression.agrees Audit.trace run
  rw [Audit.expected] at mismatch
  exact (by decide : ({observed} : Int) ≠ {expected}) mismatch

end App
"

end Theseus.Terminal.Refutation
