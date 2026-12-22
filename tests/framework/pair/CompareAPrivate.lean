import CompareCountdownRule
import AccumulatorMethods

/-! Model the original field in units of stored value. This path uses the
    two checked physical runs, independently of the public method proofs. -/
noncomputable section
namespace Accumulator.Baseline
open Theseus Logic Logic.Indexed Framework Library Iris Iris.BI Comparison Client
local bi (IProp CppGF)

def device : Model where
  allows r := decide (0 ≤ r ∧ r ≤ 10)
  debit r := if r = 10 then r else r + 1
  replies r := [if r = 10 then 0 else 1]
  reads r := r
  writes r := decide (r ≠ 10)
  slots := 1

theorem selected {p : Program} (link : Header.Linked Pair.a p) :
    Methods p advanceDef.key getDef.key concrete device := by
  constructor
  · intro γ m s r i k vs live allowed ok room
    change Supports m s at live
    dsimp only [concrete]
    apply Rule.inspect live.read
    intro h
    have range : Bound r := of_decide_eq_true (p := 0 ≤ r ∧ r ≤ 10) allowed
    have run := Single.stepRun link h range i k vs [0] (.ptr s.loc :: vs) rfl ok room
    refine Rule.lift (exit := .value (response r)) (out := after m s r) run ?_
    rw [show device.debit r = next r from rfl]
    iintro A
    imod update γ h $$ A with ⟨W,X⟩
    imodintro
    iframe W X
    ipureintro
    have effect := changed h
    refine ⟨⟨if r = 10 then 0 else 1,by simp [device],?_⟩,rfl,
      live.preserve effect (fun bad => Nat.ne_of_lt live.before bad.2),
      effect.widen (fun _ e => ⟨decide_eq_true e.1,e.2⟩)⟩
    unfold response
    split <;> rfl
  · intro γ m s r i k vs live _ ok room
    change Supports m s at live
    dsimp only [concrete]
    apply Rule.inspect live.read
    intro h
    have run := Single.getRun link h i k vs [0] (.ptr s.loc :: vs) rfl ok room
    refine Rule.lift (exit := .value (.num r)) (out := Method.padded m 1) run ?_
    have pad : heap γ m ⊢ heap γ (Method.padded m 1) :=
      heap.transport (fun _ _ hb =>
        (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) h.direct.runtime
    iintro ⟨W,X⟩
    imodintro
    ihave W := pad $$ W
    iframe W X
    ipureintro
    have kept := Changes.holes m 1 (fun _ => False)
    exact ⟨rfl,rfl,live.preserve kept id,kept⟩

#print axioms selected
end Accumulator.Baseline
