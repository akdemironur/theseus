import GrowthLink
import Theseus.Library.Mini.Witness

namespace GrowthReplay
open Theseus Library.Mini

theorem exactAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only,fun eq => eq.symm ▸ witness⟩

theorem noEarly {n : Int} (early : 1 ≤ n ∧ n ≤ 4) :
    ¬Logic.VerifiedMain program (· = n) (fun _ => False) := by
  intro wrong
  have bad := Outcome.normal.inj (wrong.only witness)
  omega

#print axioms exactAnswer
end GrowthReplay
