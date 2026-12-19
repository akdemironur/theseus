import Theseus.Applications.Seek.Borrow
import Theseus.Applications.Seek.PointerOps
import Theseus.Applications.Seek.CursorOps

/-! The generic theorem assumes the same complete dictionary as the
existing open contract. Capacity is arbitrary. -/
namespace Theseus.Applications.Seek
open Library.Search Logic Logic.Indexed

variable [labels : Labels]
variable {d : Template} {δ : Symbols} {p : Program}

theorem genericAt (checked : MatchesAt p d δ) (layout : Layout d) : Spec p d := by
  constructor
  intro γ m k vs w mode xs inputs length phase space
  refine Invocation.observed inputs.data.runtime (suffix inputs length) ?_
  intro i order stack data hd
  cases mode with
  | raw => exact Raw.dispatch checked data hd phase space
  | object => exact Objects.dispatch checked layout data hd phase space

omit labels in
theorem generic (checked : Matches p d δ) (layout : Layout d) : Spec p d :=
  @genericAt original _ _ _ (originalAt checked) layout

end Theseus.Applications.Seek
