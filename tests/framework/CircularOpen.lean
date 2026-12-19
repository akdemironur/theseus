import Theseus.Applications.CircularOriginalLink
import Theseus.Applications.CircularWindow
import Theseus.Applications.CircularWeighted
import Theseus.Library.Ring.Client

/-! Compatibility with the exact open legacy statements, including a
    universally quantified file string. Only this test imports those
    statements. The proofs can use either supplied public provider. -/
namespace Theseus.Applications.Circular
open Library.Ring Logic

theorem arbitraryWindow {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String}
    (entry : Client.Entry p file 3 (Client.Window.tail file))
    (api : API p V A I L) (restore : Recover V A) :
    VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

theorem arbitraryWeighted {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String}
    (entry : Client.Entry p file 4 (Client.Weighted.tail file))
    (method : isMethod p unequalName = true)
    (api : API p V A I L) (restore : Recover V A) :
    VerifiedMain p (· = 50) (fun _ => False) := by
  cpp_client

example : type_of% (@Client.callerWindow) := by
  intro p V A I L file entry provider
  exact arbitraryWindow entry provider.operations provider.recover

example : type_of% (@Client.callerWeighted) := by
  intro p V A I L file entry method provider
  exact arbitraryWeighted entry method provider.operations provider.recover

example : type_of% (@Client.callerWindow) := @originalWindow
example : type_of% (@Client.callerWeighted) := @originalWeighted

end Theseus.Applications.Circular
