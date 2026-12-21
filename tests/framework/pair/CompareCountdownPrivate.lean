import CompareCountdownRule
import EqualProvider

/-! Recover a private contract from the selected methods. The physical
    proofs use C's guarded execution and ownership updates. No public
    response or old-to-new value relation is assumed here. -/
noncomputable section
namespace Accumulator.Comparison
open Theseus Logic Logic.Indexed Framework Library Iris Iris.BI
local bi (IProp CppGF)

def device : Model where
  allows r := decide (0 ≤ r ∧ r ≤ 10)
  debit := Equal.spend
  replies r := [if r = 0 then 0 else 1]
  reads r := 10 - r
  writes r := decide (r ≠ 0)
  slots := 1

variable {p : Program}

theorem selected (link : Header.Linked Pair.equalA p) :
    Methods p Equal.advance.key Equal.get.key concrete device := by
  constructor
  · intro γ m s r i k vs live allowed ok room
    change Supports m s at live
    dsimp only [concrete]
    apply Rule.inspect live.read
    intro h
    have range : Bound r := of_decide_eq_true (p := 0 ≤ r ∧ r ≤ 10) allowed
    have run := Equal.run link h range i k vs [0] (.ptr s.loc :: vs) rfl ok room
    refine Rule.lift (exit := .value (Equal.answer r)) (out := Equal.done m s r) run ?_
    dsimp only [concrete,device]
    iintro A
    imod Equal.update γ h $$ A with ⟨W,X⟩
    imodintro
    iframe W X
    ipureintro
    have effect := Equal.changed h
    refine ⟨⟨if r = 0 then 0 else 1,by simp,?_⟩,rfl,
      live.preserve effect (fun bad => Nat.ne_of_lt live.before bad.2),
      effect.widen (fun _ h => ⟨decide_eq_true h.1,h.2⟩)⟩
    unfold Equal.answer
    split <;> rfl
  · intro γ m s r i k vs live allowed ok room
    change Supports m s at live
    dsimp only [concrete]
    apply Rule.inspect live.read
    intro h
    have range : Bound r := of_decide_eq_true (p := 0 ≤ r ∧ r ≤ 10) allowed
    have run := Equal.observe link h range i k vs [0] (.ptr s.loc :: vs) rfl ok room
    refine Rule.lift (exit := .value (.num (10-r))) (out := Method.padded m 1) run ?_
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
end Accumulator.Comparison
