import tests.framework.invoke.PairScope
import tests.framework.invoke.Cursor
import Theseus.Framework.ClientSearch

open InvokeCases
attribute [cpp_client_law] Sequence.start Sequence.update Sequence.observe Sequence.interleave Region.run

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  if env.header.moduleNames.contains `tests.framework.invoke.Compose then
    throwError "specialized client tactic in public imports"
