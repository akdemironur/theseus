import AccumulatorResults
import tests.framework.PackageScope

namespace Accumulator.Client.Package
open Lean Theseus Tests Logic

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPackage env [`A,`Alternative,`ClientStepA,`ClientRefuseA,`ClientStepAlternative,
    `ClientRefuseAlternative,`AccumulatorPublic,`AccumulatorClient,`Accumulator,
    `AccumulatorBindings,`AccumulatorLifetime,`AccumulatorMethods,`AccumulatorLink,
    `AlternativeModel,`AlternativeProvider,`AccumulatorAlternativeLifetime,
    `AccumulatorAlternativeLink,`AccumulatorWitness,`AccumulatorResults]
    [``Single.stepVerified,``Single.refuseVerified,``Double.stepVerified,``Double.refuseVerified,
     ``stepA_exact,``stepAlternative_exact,``refuseA_exact,``refuseAlternative_exact,
     ``rejectNoChange,``rejectAtEleven]
  let ban := [`Accumulator.Client.Reachable,``Library.Execution.witness]
  checkPass env [``Single.stepSafe,``Single.refuseSafe] (``Pair.alternative :: ban)
    [``Single.spec,``Pair.a,``VerifiedMain.normal]
  checkPass env [``Double.stepSafe,``Double.refuseSafe] (``Pair.a :: ban)
    [``Alt.spec,``Pair.alternative,``VerifiedMain.normal]

end Accumulator.Client.Package
