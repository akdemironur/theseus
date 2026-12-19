import Theseus.Applications.ChainCallerRegister
import Theseus.Library.IntList.ClientSyntax

namespace Theseus.Applications.Lists
open Library.IntList Framework.Automatic
open Library.IntList.Caller (File Input)

variable {p : Program} {V : View} {f : File} {u : Input}

theorem complete (entry : Caller.Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Complete p u.answer := by
  cpp_client

theorem verify (entry : Caller.Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Logic.VerifiedMain p (· = u.answer) (fun _ => False) :=
  (complete entry distinct fits spec).verified

end Theseus.Applications.Lists
