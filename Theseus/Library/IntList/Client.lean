import Theseus.Library.IntList.ClientScript

/-! Verify any matching imported two-list client against the same
public interface, including the cleanup obligation before return. -/
namespace Theseus.Library.IntList.Client
open Caller

variable {p : Program} {V : View} {f : File} {u : Input}

theorem complete (entry : Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Complete p u.answer :=
  script entry distinct fits spec

theorem verify (entry : Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Logic.VerifiedMain p (· = u.answer) (fun _ => False) :=
  (complete entry distinct fits spec).verified

end Theseus.Library.IntList.Client
