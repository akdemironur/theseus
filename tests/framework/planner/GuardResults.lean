import GuardLink
import GuardWitness

/-! Join the open clients and the separate reachability proofs here. -/
open Theseus Logic

namespace GuardMove
open Campaign

theorem answer (r : Outcome) : OutcomeOf program r ↔ r = .normal 27 :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩

theorem rejectThree : ¬VerifiedMain program (· = 3) (fun _ => False) := by
  intro wrong
  cases Outcome.normal.inj (wrong.only witness)

#print axioms answer
#print axioms rejectThree
end GuardMove

namespace GuardPop

theorem answer (r : Outcome) : OutcomeOf program r ↔ r = .normal 39 :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩

theorem rejectSecond : ¬VerifiedMain program (· = 76) (fun _ => False) := by
  intro wrong
  cases Outcome.normal.inj (wrong.only witness)

#print axioms answer
#print axioms rejectSecond
end GuardPop
