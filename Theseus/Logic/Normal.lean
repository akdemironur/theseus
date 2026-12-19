import Theseus.Logic.WP

/-! All finite prefixes of an ordinary single-result application. -/
namespace Theseus.Logic

def NormalResult (p : Program) (answer : Int) : Prop :=
  ∀ s, Reaches p .all (initial p) s →
    match s with
    | .live .. => ∃ t, Step p .all s t
    | .final (.normal z) => z = answer
    | .final (.terminated _) | .final (.fault _) => False

theorem VerifiedMain.normal {p : Program} {answer : Int}
    (checked : VerifiedMain p (· = answer) (fun _ => False)) : NormalResult p answer := by
  intro s path
  have safe := adequacy checked s path
  cases s with
  | live => exact safe
  | final o => cases o <;> exact safe

end Theseus.Logic
