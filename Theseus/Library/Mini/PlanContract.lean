import Theseus.Library.Mini.PlanModel
import Theseus.Logic.IndexedMethod

/-! Shared plan lifetime and independent mutable budget. A vector may
refer to the plan but cannot issue an additional budget assertion. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure PlanView where
  live : Plan → Memory → Prop
  own : GName → Plan → Budget → Assertion
  runtime : ∀ {r m}, live r m → m.constantFloor = none
  address : ∀ {r m}, live r m → m.address (.loc r.loc) = .ok (.ptr r.loc)
  extend : ∀ {r m out}, live r m →
    (∀ j, j < m.blocks.size → r.owns j → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live r out

end Theseus.Library.Mini
