import Theseus.Library.Reverse.Client
import Theseus.Library.Reverse.Body
import Theseus.Library.Reverse.Instance

/-! Close the two independent source proofs with the checked translation. -/
namespace Theseus.Library.Reverse
open Logic

theorem spec : Spec program source.fn := implementation matches_program source_valid

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  Client.caller (l := source.loc) rfl spec

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal n) => n = 42
    | .final (.terminated _) | .final (.fault _) => False := by
  have result := adequacy verified s path
  cases s with
  | live => exact result
  | final o => cases o <;> exact result

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 42 :=
  verified.only path

end Theseus.Library.Reverse
