import ChecksumSplit
import ChainCompareManual
import tests.framework.KernelDeps

namespace Theseus.Tests.InferSplit
open Templates Remove Lean

theorem applyManual (arm : Facts .checksum) : ChainCompare.Checksum :=
  realize ChainCompare.byHand arm

theorem manual : ChainCompare.Checksum := by infer_all .checksum using applyManual

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``ChainCompare.splitCall,``Checksum.invocation,``Checksum.automatic,
    ``Checksum.template,``InvariantList.invocation,``AuxiliaryCases.generated,
    ``AuxiliaryChecksum.client,``AuxiliaryChecksum.restore,``AuxiliaryChecksum.divide,
    ``AuxiliaryChecksum.replay]
  let shared := [``realize,``Checksum.call,``ChainCompare.restore,``ChainCompare.divide,
    ``ChainCompare.segment,``inferCap,``inferDrop,``inferFields]
  let hand := [``manual,``ChainCompare.byHand,``ChainCompare.carry]
  checkPass env [``assisted] (old ++ hand) (``helper :: shared)
  checkPass env [``manual] (old ++ [``assisted,``helper]) (hand ++ shared)
  checkPass env [``helper] (old ++ hand)
    [``List.rec,``AuxiliaryCases.relink.eq_2,``Framework.Segments.Shape.rows_append]

#print axioms manual
end Theseus.Tests.InferSplit
