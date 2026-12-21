import Check
import First
import tests.framework.KernelDeps

/-! Check the two application proofs before allowing a concrete witness.
    Require independent proof modules with identical framework imports. -/
open Lean Theseus Tests Framework.Buffer Framework.Buffer.Scalar Demo

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  for mod in [`LowerBound,`CountEqual,`First] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing module {mod}"
    let imports := (env.header.moduleData[idx]!.imports.map (·.module)).toList
    let expected := if mod == `First then `FirstProgram else `Program
    unless imports.filter (· != `Init) == [`Theseus.Framework.ScalarCall,expected] do
      throwError "{mod} has different direct dependencies {imports}"
  let blocked := [`Theseus.Library,`Theseus.Applications,`Theseus.initial_sound,
    `Theseus.run,``exampleMain,``Runs.write,``Logic.Indexed.slice.update]
  let common := [``Framework.Buffer.Scalar.implement,``Framework.Buffer.Scalar.invoke,``bindAll,``Body.finish,
    ``Reads.atIndex,``Run.branch,``Run.returnInt,``layoutOf]
  checkPass env [``First.correct] (`Demo :: blocked) (``First.program :: common)
  checkPass env [``LowerBound.correct] (`Demo.CountEqual :: `First :: blocked)
    ([``Demo.program,``LowerBound.partition,``LowerBound.half,``Run.loop,``Run.localWrite] ++ common)
  checkPass env [``CountEqual.correct] (`Demo.LowerBound :: `First :: blocked)
    ([``Demo.program,``CountEqual.advanceCount,``Run.loop,``Run.increase] ++ common)
  for (client,proof,emptyCase,other) in [(``lowerQuery,``LowerBound.correct,``lowerEmpty,`Demo.CountEqual),
      (``countQuery,``CountEqual.correct,``countEmpty,`Demo.LowerBound)] do
    let isolated := other :: `First :: blocked
    checkPass env [client] isolated [proof,``Framework.Buffer.Scalar.Contract.call,``wp_call_args,``call_args_order,
      ``Logic.Indexed.slice.lookup,``Frame.restore]
    checkPass env [emptyCase] isolated [proof,``Demo.empty]
  checkPass env [``exampleMain] [`Demo.LowerBound,`Demo.CountEqual,`First]
    [``Demo.program,``Library.Execution.witness]
