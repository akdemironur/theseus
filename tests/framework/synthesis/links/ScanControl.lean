import ScanInstall
import PhysicalReject
import tests.framework.KernelDeps

namespace Theseus.Tests.InferScan
open Lean Remove Framework

theorem physical : LinkedCall := by infer_all .scan using PhysicalScan.invoke

set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``WhileSearch.scan,``Templates.Scan.scan,``Templates.Scan.automatic,
    ``Templates.Scan.template,``JointSearch.invoke,``PhysicalScan.generated,
    ``Applications.Seek.Objects.dispatch,``Applications.Seek.Operations.traverse]
  let core := [``install,``walk,``roomAt,``moveAt,``Templates.Scan.terminal,
    ``Applications.Seek.Objects.first,``Applications.Seek.Objects.second,
    ``Applications.Seek.finish_call,``Applications.Seek.return_value,``VC.Plan.run]
  let auto := [``PhysicalScan.invoke,``PhysicalScan.count,``PhysicalScan.walk,
    ``Physical.Checked.advance,``Physical.Checked.stop,``Physical.Edits.frame]
  let all := [``inferCap,``inferFields,``inferDrop]
  let cap := [``capStart,``capNext]
  let fields := [``fieldsStart,``fieldsNext]
  let fixedParts := cap ++ fields ++ [``manualDrop]
  let arms := [
    (``explicitBody,fixedParts ++ [``explicitPart]),(``fixed,[``Templates.direct]),
    (``math,all),(``physical,all),(``noRank,[``inferCap,``inferFields,``manualDrop]),
    (``noInvariant,cap ++ [``explicitPart,``inferFields,``inferDrop]),
    (``noFields,fields ++ [``explicitPart,``inferCap,``inferDrop])]
  let exclusive := all ++ fixedParts ++ [``explicitPart,``Templates.direct]
  for (name,needed) in arms do
    let .thmInfo h ← getConstInfo name | throwError "missing theorem {name}"
    unless Kernel.isDefEqGuarded env {} h.type (← getConstInfo ``JointSearch.invoke).type do
      throwError "different public invocation for {name}"
    let other := (arms.map Prod.fst).filter (· != name)
    let blocked := old ++ other ++ (exclusive.filter fun n => !needed.contains n)
    if name == ``physical then
      checkPass env [name] (blocked ++ [``walk,``install]) (auto ++ needed)
    else
      checkPass env [name] (blocked ++ auto) (core ++ needed)
  checkPass env [``PhysicalScan.rejected] old [``PhysicalScan.altered]

#print axioms physical

end Theseus.Tests.InferScan
