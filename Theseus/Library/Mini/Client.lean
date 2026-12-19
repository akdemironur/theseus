import Theseus.Library.Mini.ClientRules

/-! The same caller proof accepts generated requests, failure credits,
payloads, aliased sources and final non-growing reserve histories. -/
namespace Theseus.Library.Mini.Caller

theorem verify {p : Program} {c : Views} {g : File} {a : Input}
    (entry : Entry p g a) (ok : Valid g a) (spec : Spec p c) :
    Logic.VerifiedMain p (· = a.answer) (fun _ => False) :=
  (complete entry ok spec).verified

end Theseus.Library.Mini.Caller
