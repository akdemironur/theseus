import CommandCost
import Theseus.Framework.ChoiceMode
import Theseus.Framework.ReceiptFile

/-! Measure just the bounded policy decision. The emitted candidate and
the externally loaded one go through the same typed proof in both arms. -/
namespace Choices.Measured
open Lean Meta Elab Term Theseus.Framework.Revalidate

elab "resolve_file% " header:term:arg cfg:term:arg p:term:arg : term => do
  let (h,c,q) ← CommandCost.dependency do
    let h ← ChoiceTrace.closed header ``Profile
    let c ← ChoiceTrace.closed cfg ``Policy
    let q ← ChoiceTrace.closed p ``Plan
    pure (h,c,q)
  let steps ← CommandCost.search (ChoiceTrace.select c q)
  let tape ← ChoiceTrace.render q steps
  return mkApp3 (mkConst ``File.mk) (toExpr (1 : Nat)) h tape

elab "load_file% " name:str : term => CommandCost.replay do
  let query ← `(term| cpp_receipt% $name)
  elabTermAndSynthesize query (some (mkConst ``File))

elab "validate% " proof:term:arg : term <= ty => CommandCost.validation do
  let pr ← elabTermEnsuringType proof ty
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars pr

end Choices.Measured
