import Theseus.Framework.Residual
import Lean.Elab.Term
import Lean.Meta.Reduce

/-! Generate closed residual data. A consumer must separately discharge
    `specialize p qs = some rows` in the kernel before using any rule. -/
namespace Theseus.Framework.Residual
open Lean Meta Elab Term

elab "cpp_residual% " program:term:arg sites:term:arg : term => withTransparency .all do
  let p ← instantiateMVars (← elabTermAndSynthesize program (some (mkConst ``Program)))
  let qs ← instantiateMVars (← elabTermAndSynthesize sites (some (mkApp (mkConst ``List [.zero])
    (mkConst ``Site))))
  let input ← mkAppM ``specialize #[p,qs]
  if input.hasMVar || input.hasFVar || input.hasLooseBVars then
    throwErrorAt sites "specialization requires a closed program and skeleton"
  let result ← whnf input
  unless result.isAppOf ``Option.some do
    throwErrorAt sites "missing, ambiguous or unsupported site, or more than eight sites"
  let rows ← reduce result.appArg!
  check rows
  unless ← isDefEq input (← mkAppM ``Option.some #[rows]) do
    throwErrorAt sites "invalid residual reduction"
  return rows

end Theseus.Framework.Residual
