import Choices
import tests.framework.AuditParts

namespace Choices
open Lean Theseus.Framework.Revalidate ChoiceTrace Theseus.Tests

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``countTape,``resetTape] [``Policy.choose,``Plan.resolve,``Plan.encode,
      ``ChoiceTrace.collect,``ChoiceTrace.select,``File.propose,``File.parse]
    [``Plan.Loaded,``Plan.readBack,``Count.Replay.prior,``OwnerReset.Replay.prior,
      ``Choices.count,``Choices.reset]
  checkPass env [``ChoiceTrace.loaded] [``File.parse,``Plan.encode]
    [``ChoiceTrace.read,``ChoiceTrace.selected,``ChoiceTrace.result,``Plan.resolve,``Policy.choose,``Plan.readBack]
  checkPass env [``countAttempts,``resetAttempts] [``Plan.readBack]
    [``ChoiceTrace.count,``attempted,``visit,``ChoiceTrace.run]
  checkParts env [`Theseus.Framework.ChoiceTrace,`Theseus.Framework.ChoiceMode,`Choices] []
    [``refused,``allRejected,``first,``ranked,``cheaper,``disabled,``ChoiceTrace.loaded]

end Choices
