import tests.framework.invoke.Check
import tests.framework.invoke.InstallScopeCombined

/-! Test the import environment before the separate comparison with the
    historical statement. Even an unused declaration fails this check. -/
namespace InvokeCases.Isolated
open Lean Theseus Theseus.Tests DerivedPair Combined.Native ProjectedScope

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

#cpp_result CombinedAB (Pair.ab,Pair.clientAB,7,"main")
#cpp_expect CombinedAB.caller : forward.requiresPair ab
#cpp_expect CombinedAB.installed : Owner.Client.Complete Pair.clientAB 7 19
  [.entered ⟨⟨11,0⟩,0,ab.b.destroy⟩,.entered ⟨⟨6,0⟩,0,ab.b.destroy⟩]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for name in [`Combined.main,`Combined.pos,`Combined.total,`Combined.first,`Combined.second,
      `Combined.move,`Combined.src,`Combined.dst,`Combined.held,`Combined.Declare,`Combined.Started,
      `Combined.Native.Checked,`Combined.Native.abChecked,`Combined.Native.baChecked,
      `Accumulator.Client.verify,`Accumulator.Client.step,`Accumulator.Client.refuse,
      `Owner.Client.transferMain,`Owner.Install.transferVerified] do
    if env.contains name then throwError "visible prior declaration {name}"
  for mod in [`CombinedClient,`OwnerInstall,`PairedOpenAB,`PairedOpenBA,`PairedLink,
      `tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined] do
    if env.header.moduleNames.contains mod then throwError "unexpected prior import {mod}"
  let caller := ``CombinedAB.caller
  let installed := ``CombinedAB.installed
  let witnesses := [``CombinedAB.witness,``Library.Execution.witness]
  let opposite := [``Pair.ba,``Pair.clientBA,``ProjectedScope.reverse]
  checkModules env [`OpenBindings,`OpenContract,`tests.framework.invoke.ScopeCombined]
    (opposite ++ [`Owner.Provider,`Owner.Native,`Combined.Install,`ProjectedScope.Outer,``provideAB])
    [caller,``CombinedAB.witness,``forward,``Shape.requiresPair]
  checkPass env [caller] (witnesses ++ opposite)
    [``Sequence.interleave,``Sequence.update,``Sequence.observe,``Region.run,``Owner.Client.send]
  checkPass env [installed] (witnesses ++ opposite)
    [caller,``Combined.Install.specAB,``Outer.lifeAB,``Owner.Native.combinedAB,``provideAB]
  Check.verify env `InvokeCases.CombinedAB opposite [installed,caller] false

end InvokeCases.Isolated
