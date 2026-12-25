import Theseus.Library.Search.PointerSlots
import Theseus.Applications.Seek.Session

/-! The two pointer locals use distinct names in a single scope. Each
initializer forms its endpoint after the new name has been installed. -/
namespace Theseus.Applications.Seek

open Library Library.Search
open Logic Logic.Indexed

alias facts := Library.Search.Names.Fresh.facts
alias pair := Library.Search.Names.Fresh.pair
alias single := Library.Search.Names.Fresh.single

namespace Raw
variable [labels : Labels]
variable {d : Template} {w : Window d} {m : Memory} {n : Names}
  {p : Program} {i j count : Nat} {k : Code} {vs : Stack} {b : Block}

export Library.Search.Raw (it stop stage active once)

alias size := Library.Search.Raw.size
alias prior := Library.Search.Raw.prior
alias runtime := Library.Search.Raw.runtime
alias bound := Library.Search.Raw.bound
alias leave := Library.Search.Raw.leave

theorem first (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    Exec p (Marked.init d n .raw) (params w n m).enter
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first))) := by
  refine Library.Search.Raw.declareFirst fresh inputs space ?_
  intro r names cur
  exact Bound.first names cur _ _

theorem second (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    Exec p (Marked.finish d n .raw)
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first)))
      (active w n m w.first) := by
  refine Library.Search.Raw.declareStop fresh inputs space ?_
  intro r names cur
  exact Bound.last names cur _ _

theorem start (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (entry d n .raw k) vs (params w n m).enter)
      (.live (testCode d n .raw ++ tail d n .raw k) vs (active w n m w.first)) :=
  (first fresh inputs space _ _).trans ((second fresh inputs space _ _).trans (Segment.one rfl rfl))

end Raw
end Theseus.Applications.Seek
