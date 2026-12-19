import Theseus.Library.Queue.ChecksB
import Theseus.Library.Queue.ClientStart

/-! Open caller for queue_b.cpp. -/
namespace Theseus.Library.Queue.ClientB
open Client

theorem caller {p : Program} {V : View}
    (entry : Entry p source 2 0 checks (.out 12)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 20) (fun _ => False) :=
  verify spec entry ⟨by decide,by decide,by decide⟩
    (by decide) (by decide) (by unfold Logic.Fits; decide) (by decide) (by decide)

end Theseus.Library.Queue.ClientB
