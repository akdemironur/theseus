import Theseus.Library.RefArray.ClientRules

/-! The same open caller verifies direct and member projections,
with arbitrary admissible values, call counts and interior aliases. -/
namespace Theseus.Library.RefArray.Caller

theorem verify {α : Type} {p : Program} {d : Template} {g : File} {E : Element α}
    {V : View α} {mid : List Bool} {choice : Bool} {pre : List Stmt} {a b : Int}
    (entry : Entry p d g E mid pre) (req : Request d g mid choice)
    (prep : Prepared p d g E pre a b) (spec : Spec p d V E) (setup : Setup p d V E) :
    Logic.VerifiedMain p (· = pick a b choice) (fun _ => False) :=
  (complete entry req prep spec setup).verified

end Theseus.Library.RefArray.Caller
