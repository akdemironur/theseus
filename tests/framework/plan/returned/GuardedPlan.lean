import ReturnRead
import Theseus.Framework.DischargePlan

namespace MixOwner
open Theseus.Framework.Automatic

/-- Apply an operation inside the returning block only if its public rule
    actually matches. Other returns still use the ordinary client rules. -/
macro "cpp_observe_move" " against " expected:term:arg : tactic =>
  `(tactic| cpp_discharge? against $expected
    | cpp_automatic_start
    | (repeat' first
        | apply GateJoin.gate false
        | apply GateJoin.gate true
        | (apply Run.innerExpression; case' read => cpp_apply_operation)
        | cpp_automatic_step)
    | exact MixOwner.checked)

end MixOwner
