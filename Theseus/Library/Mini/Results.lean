import Theseus.Library.Mini.ClientLink
import Theseus.Library.Mini.Witness

/-! Actual reachability and the universal guarantee meet here. The
four early error returns in vector.cpp all contradict the result. -/
namespace Theseus.Library.Mini

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨clientVerified.only,fun h => h.symm ▸ witness⟩

theorem reject_early {n : Int} (early : 1 ≤ n ∧ n ≤ 4) :
    ¬ Logic.VerifiedMain program (· = n) (fun _ => False) := by
  intro wrong
  have equality := Outcome.normal.inj (wrong.only witness)
  omega

end Theseus.Library.Mini
