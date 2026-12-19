import Theseus.Library.Mini.ClientFrame
import Theseus.Library.Mini.Creator
import Theseus.Library.Mini.LocalRules
import Theseus.Library.Mini.CounterRules
import Theseus.Library.Mini.HistoryLink
import Theseus.Library.Mini.NoGrowSteps
import Theseus.Library.Mini.DestroyRules

/-! A single set of linked method contracts for the rollback client
and its generated variants, independent of the client translation unit. -/
namespace Theseus.Library.Mini

noncomputable def views : Caller.Views := ⟨concrete,concretePlan,localView⟩

theorem implementation {p : Program} (link : Header.Linked library p) : Caller.Spec p views :=
  ⟨locals link,counters p,sharing,fun h hit => Layout.bound h (.inl (.inr hit)),
    constructor link,observers link,noGrowth link,Push.implementation link,Reserve.implementation link,
    Relocate.implementation link,destructor link,planDestructor p⟩

end Theseus.Library.Mini
