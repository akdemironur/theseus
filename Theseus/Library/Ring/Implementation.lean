import Theseus.Library.Ring.Provision
import Theseus.Library.Ring.EndRule
import Theseus.Library.Ring.Recovery

/-! Link any caller with a matching selection to one implementation. -/
namespace Theseus.Library.Ring

theorem implementation {p : Program} (link : Header.Linked library p) :
    Client.Provided p concrete attached iterator IteratorResult.lifetime :=
  ⟨api link,recover⟩

end Theseus.Library.Ring
