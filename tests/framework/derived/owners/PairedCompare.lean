import PairedCompatibility
import CombinedLinks

/-! Downstream check against the actual original interface. Neither the
    open proofs nor the installations import this comparison. -/
namespace ProjectedScope
open Lean Theseus.Tests Combined.Native

theorem exact {p : Theseus.Program} (d : Source p) : published d = ClientAt d := rfl

theorem clientAB : ClientAt ab := asBeforeAB
theorem clientBA : ClientAt ba := asBeforeBA

set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [`Combined.verify,``Combined.Native.clientAB,``Combined.Native.clientBA,
    `Combined.Install,`Owner.Native,`Owner.Provider,``Theseus.Library.Execution.witness]
  checkPass env [``clientAB] (``Pair.clientBA :: old) [``ClientAt,``asBeforeAB,``AB.caller]
  checkPass env [``clientBA] (``Pair.clientAB :: old) [``ClientAt,``asBeforeBA,``BA.caller]

#print axioms clientAB
#print axioms clientBA

end ProjectedScope
