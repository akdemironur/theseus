import Theseus.Library.Mini.Client
import Theseus.Library.Mini.ClientSource

/-! Source-independent public method proof of vector.cpp using the
    established checked caller. The saved first remains comparable
    through the two failures and is abandoned after the aliased push. -/
namespace GrowthReplay
open Theseus Library.Mini

theorem runClient {c : Caller.Views} (calls : Caller.Spec program c) :
    Caller.Complete program 42 := Caller.complete clientEntry clientValid calls

end GrowthReplay
