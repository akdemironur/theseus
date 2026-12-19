import Theseus.Framework.Select
import Lean.Elab.Tactic
import Lean.Elab.ConfigEval.Instances

/-! Selection diagnostics run during elaboration. Successful terms retain
the kernel check of the query and the lookup certificate. -/
namespace Theseus.Framework
open Lean Meta Elab Term

elab "cpp_select% " r:term:arg : term => withTransparency .all do
  let e ← instantiateMVars (← elabTermAndSynthesize r none)
  let result ← whnf e
  if result.isAppOf ``Except.error then
    let parts ← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalStringExpr result.appArg!
    throwErrorAt r "C++ selection failed, {String.intercalate " " parts}"
  unless result.isAppOf ``Except.ok do
    throwErrorAt r "expected a concrete declaration query, got {← inferType e}"
  mkAppM ``checked #[e, ← mkEqRefl (mkConst ``Bool.true)]

end Theseus.Framework
