import Theseus.Library.Dynamic.Client
import Theseus.Library.Dynamic.Source
import Theseus.Library.Reverse.Body

/-! Close the dynamic caller through the exact header slot. -/
namespace Theseus.Library.Dynamic
open Logic

theorem reverse_spec {p : Program} (link : Header.Linked library p) : Reverse.Spec p source.fn :=
  Reverse.implementation (matching link) valid

theorem verified : VerifiedMain program (· = 30) (fun _ => False) :=
  Client.verify (left := [7]) (xs := [10,20,30]) (right := [9])
    entry (by decide) (by simp [Fits]) (by decide) (by decide) (reverse_spec linked)

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal n) => n = 30
    | .final (.terminated _) | .final (.fault _) => False := by
  have result := adequacy verified s path
  cases s with
  | live => exact result
  | final o => cases o <;> exact result

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 30 :=
  verified.only path

end Theseus.Library.Dynamic
