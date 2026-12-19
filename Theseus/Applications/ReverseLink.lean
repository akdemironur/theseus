import Theseus.Applications.ReverseNative
import Theseus.Library.Reverse.Client
import Theseus.Library.Reverse.Instance

namespace Theseus.Applications.Range
open Library.Reverse Logic

theorem spec : Spec program source.fn := reverseNative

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

end Theseus.Applications.Range
