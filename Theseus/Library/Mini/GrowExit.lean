import Theseus.Library.Mini.ParameterFrame
import Theseus.Library.Mini.GrowCall

/-! A body may allocate, transfer ownership and unwind before it leaves
the three arguments behind. Retiring those arguments preserves both
the earlier blocks and every block appended by the body. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

export ParameterFrame (close close_other close_size close_Ready close_plan)

abbrev Returning (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) :=
  ParameterFrame.Returning (scope m.blocks.size).names m s n last out

variable {m out : Memory} {s : Site} {n : Nat} {last : Addr}

theorem returning (rt : m.constantFloor = none)
    (scopes : out.scopes = (frame m s n last).scopes)
    (keep : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 →
      out.blocks[j]? = (frame m s n last).blocks[j]?) : Returning m s n last out :=
  ⟨scopes,(keep _ (by omega) (by omega)).trans self,
    (keep _ (by omega) (by omega)).trans (capacity rt).present,
    (keep _ (by omega) (by omega)).trans (pointer rt).present⟩

end Theseus.Library.Mini.Grow
