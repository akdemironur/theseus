import Theseus.Library.Queue.ChecksA
import Theseus.Library.Queue.ClientStart

/-! Open caller for queue_a.cpp. -/
namespace Theseus.Library.Queue.ClientA
open Client

theorem caller {p : Program} {V : View}
    (entry : Entry p source 3 123 checks (.size 18)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 0) (fun _ => False) :=
  verify spec entry ⟨by decide,by decide,by decide⟩
    (by decide) (by decide) (by unfold Logic.Fits; decide) (by decide) (by decide)

end Theseus.Library.Queue.ClientA
