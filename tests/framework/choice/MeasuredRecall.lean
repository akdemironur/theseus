import Measured
import Theseus.Framework.ProofRecall

namespace Choices.Measured
open Lean Elab Term Theseus.Framework

elab "reopen_file% " filename:str x:term:arg : term <= ty => do
  let proposed ← CommandCost.replay <| ProofRecall.load filename.getString
  let arg ← elabTermAndSynthesize x none
  CommandCost.validation <| ProofRecall.applyChecked proposed arg ty

end Choices.Measured
