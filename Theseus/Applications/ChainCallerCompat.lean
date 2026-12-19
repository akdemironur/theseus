import Theseus.Applications.ChainCallerGeneric
import Theseus.Library.IntList.ClientStart

/-! Type compatibility only. The launch continuation is defined in a
module containing old caller lemmas which no open proof imports. -/
namespace Theseus.Applications.Lists
open Library.IntList
open Library.IntList.Caller (File Input)

variable {p : Program} {V : View} {f : File} {u : Input}

theorem original (entry : Caller.Entry p f u) (distinct : f.Distinct) (fits : u.Fits) (spec : Spec p V) :
    Caller.Complete p u.answer :=
  complete entry distinct fits spec

end Theseus.Applications.Lists
