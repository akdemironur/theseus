import Theseus.Applications.ReverseCaller
import Theseus.Applications.ReverseNative

namespace Theseus.Applications.Range
open Logic Library.Reverse

theorem automated : VerifiedMain program (· = 42) (fun _ => False) :=
  caller reverseNative

theorem reachable (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal n) => n = 42
    | .final (.terminated _) | .final (.fault _) => False := by
  have verified := adequacy automated s path
  cases s with
  | live => exact verified
  | final o => cases o <;> exact verified

end Theseus.Applications.Range
