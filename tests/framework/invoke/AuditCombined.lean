import tests.framework.invoke.Check
import tests.framework.invoke.InstallCombined

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Tests Combined Combined.Native

#cpp_result CombinedAB (Pair.ab,Pair.clientAB,7,"main")
#cpp_expect CombinedAB.caller :
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec Pair.clientAB ab.a.advance ab.a.get V →
    ∀ life : Accumulator.Client.Lifetime Pair.clientAB ab.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops Pair.clientAB ab.b W → Owner.Client.Active W →
    Owner.Destroy Pair.clientAB ab.b.destroy W →
    Declare Pair.clientAB ab.b ab.ctor W → Owner.Client.Complete Pair.clientAB 7 19
      [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ab.b.destroy⟩]
#cpp_expect CombinedAB.installed : Owner.Client.Complete Pair.clientAB 7 19 (entries ab.b)

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Combined.verify,`Combined.nested,`Combined.cleanup,`Combined.observe,
    `Combined.advance,`Combined.Native.clientAB,`Combined.Install.completeAB,`Combined.Install.verifiedAB,
    `Combined.Reachable,`Combined.exactAB,`Accumulator.Client.verify,`Owner.Client.transferMain,
    ``Pair.clientBA,``Pair.ba]
  Check.verify env `InvokeCases.CombinedAB banned [``CombinedAB.installed,
    ``Install.specAB,``Install.lifeAB,``Install.stableAB,``Install.declareAB,``Install.destroyAB,
    ``Owner.Native.combinedAB] false
  checkModules env [`tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined,
    `tests.framework.invoke.Cursor,`tests.framework.invoke.PairScope,`tests.framework.invoke.Region]
    banned [``CombinedAB.caller,``CombinedAB.safe]
  checkPass env [``CombinedAB.caller]
    [`Owner.Provider,`Owner.Move,`Owner.Native,`Combined.Install,`Accumulator.concrete,
     ``CombinedAB.witness,``Library.Execution.witness]
    [``Sequence.interleave,``Sequence.update,``Sequence.observe,``Region.run,``Region.close,
      ``Region.retire,``Owner.Client.send,``Accumulator.Spec.advance,``Accumulator.Spec.get]

end InvokeCases
