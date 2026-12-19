import Theseus.Applications.OwnerLaunch
import Theseus.Library.Unique.Link
import Theseus.Applications.QueueOriginalLink
import Theseus.Applications.SeekOriginalLink
import Theseus.Applications.ChainOriginalLink
import Theseus.Applications.ReverseOriginalLink
import Theseus.Library.Queue.Link
import Theseus.Library.Reverse.Link
import Theseus.Library.IntList.Link
import Theseus.Library.Search.Link

/- Only the comparison imports the predecessor certificates. -/
namespace Theseus
open Library Applications

example : type_of% (@Library.Unique.implementation) := @Applications.Owner.implementation
example : type_of% (@Library.Unique.Client.callerA) := @Applications.Owning.callerA
example : type_of% (@Library.Unique.Client.callerB) := @Applications.Owning.callerB
example : type_of% (@Library.Unique.verifiedA) := @Applications.Owning.Launch.verifiedA
example : type_of% (@Library.Unique.verifiedB) := @Applications.Owning.Launch.verifiedB
example : type_of% (@Queue.ClientA.caller) := @Bounded.originalA
example : type_of% (@Queue.ClientB.caller) := @Bounded.originalB
example : type_of% (@Queue.verifiedA) := @Bounded.compareA
example : type_of% (@Queue.verifiedB) := @Bounded.compareB
example : type_of% (@Search.Caller.verify) := @SeekClient.verify
example : type_of% (@Search.verifiedPointer) := @SeekClient.comparePointer
example : type_of% (@Search.verifiedCursor) := @SeekClient.compareCursor
example : type_of% (@Reverse.verified) := @Range.compare
example : type_of% (@IntList.Client.verify) := @Lists.verify
example : type_of% (@IntList.verified) := @Lists.compare

example {p : Program} {V : Queue.View}
    (entry : Queue.Client.Entry p Queue.ClientA.source 3 123 Queue.ClientA.checks (.size 18))
    (spec : Queue.Spec p V) : Logic.VerifiedMain p (· = 0) (fun _ => False) := by
  fail_if_success exact Bounded.originalB entry spec
  exact Bounded.originalA entry spec

end Theseus
