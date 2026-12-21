import LawBoundary
import LawHidden

namespace Theseus.Tests.LawReview
open Lean LawBoundary RecurrenceCases ReviewedSteps

def supply := [(``InputMath.product,``Int.mul_le_mul),(``InputMath.nonnegative,``Int.mul_nonneg)]

private def mustReject (result : Except String Unit) (reason : String) : CoreM Unit := do
  let .error why := result | throwError "accepted a forbidden input"
  unless why == reason do throwError "wrong rejection {why}"

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  ofExcept (review env `LawInputs supply)
  mustReject (review env `LawInputs supply.tail) "unreviewed declarations"
  mustReject (review env `LawHidden supply) "additional imports"
  mustReject (inspect env ``seriesStep ``Int.mul_le_mul) "different law type"
  mustReject (inspect env ``HiddenLaw.step ``Int.mul_le_mul) "unexpected proof body"
  mustReject (inspect env ``HiddenLaw.equation ``Int.mul_nonneg) "unexpected proof body"
  checkPass env [``HiddenLaw.step] [] [``seriesStep]
  checkPass env [``HiddenLaw.equation] [] [``checksumFormula]
  checkModules env [`LawInputs] [`Theseus,`ReviewedSteps,`HiddenLaw] (supply.map Prod.snd)
  -- A dormant proof can even hide in a lambda binder's type. Retain the
  -- application spine and require the exact original domain at every step.
  let some (.thmInfo good) := env.checked.get.find? ``InputMath.product
    | throwError "missing product"
  let .lam n t b i := good.value | throwError "expected product abstraction"
  let some secret := env.checked.get.find? ``seriesStep | throwError "missing step"
  let binder := Expr.letE `unused secret.type (mkConst ``seriesStep) t true
  let suspect := Expr.lam n binder b i
  let .ok inferred := Kernel.check env {} suspect | throwError "malformed binder control"
  unless Kernel.isDefEqGuarded env {} inferred good.type do throwError "changed binder type"
  if direct suspect good.type ``Int.mul_le_mul then throwError "missed hidden binder"
  let denied := [``seriesSafe,``checksumSafe,``seriesStep,``checksumStep,`HiddenLaw]
  let laws := supply.map Prod.fst
  checkModules env [`LawSteps] denied laws
  for (goal,ref,site) in [(``strideUpdate,``seriesStep,``old),(``sumUpdate,``checksumStep,``updated)] do
    let some lhs := env.checked.get.find? goal | throwError "missing result"
    let some rhs := env.checked.get.find? ref | throwError "missing control"
    unless Kernel.isDefEqGuarded env {} lhs.type rhs.type do throwError "changed endpoint {goal}"
    checkPass env [goal] denied (site :: laws)

end Theseus.Tests.LawReview
