import TreeCaller
import TreeBody

namespace Theseus.Tests.TreeLink
open TreeInput Framework Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = 3) (fun _ => False) :=
  TreeCaller.caller rfl (TreeBody.implementation linked)

theorem inferred : VerifiedMain program (· = 3) (fun _ => False) :=
  TreeCaller.caller rfl (TreeBody.optIn linked)

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal n) => n = 3
    | .final (.terminated _) | .final (.fault _) => False := by
  have result := adequacy inferred s path
  cases s with
  | live => exact result
  | final o => cases o <;> exact result

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 3 :=
  verified.only path

#print axioms safe
#print axioms only
end Theseus.Tests.TreeLink
