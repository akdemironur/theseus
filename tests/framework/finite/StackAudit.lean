import StackControls
import tests.framework.AuditParts

namespace BitStack
open Lean Theseus Tests Framework Framework.Finite Logic

#print axioms operations
#print axioms caller
#print axioms linked
#print axioms witness
#print axioms exactResult
#print axioms wrongOrder
#print axioms staleCodes
#print axioms notClosed
#print axioms uncovered
#print axioms Provider.owned
#print axioms Provider.prefix
#print axioms Sound.invariant

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let witnesses := [``witness,``run,``initial_sound,`Theseus.Library.Execution]
  checkPass env [``operations] ([``program,``caller,``linked,``answer] ++ witnesses)
    [``header,``api,``Direct.prove,``Definition.link,``Ready.ret,``Ready.scope,
     ``Ready.take,``Ready.pass,``quotient,``remainder,``Source.Updates.assign]
  checkPass env [``caller] ([``header,``operations,``linked,``Direct.prove,``Provider.expose] ++ witnesses)
    [``api,``program,``Interface,``Source.Main.call,``Source.Resume.call,``outer,``Source.Finish.ret]
  checkPass env [``linked] witnesses
    [``Certified.link,``Covers,``Header.Linked,``operations,``caller,``Direct.public,
      ``Provider.owned,``Provider.prefix,``Sound.invariant,``Triple.frame,``VerifiedMain.normal]
  checkPass env [``witness] [``header,``operations,``caller,``linked,``api]
    [``Library.Execution.witness,``program,``answer]
  checkPass env [``exactResult] [] [``witness,``linked,``VerifiedMain.only]
  checkParts env [`Theseus.Framework.Finite,`Theseus.Framework.FiniteAPI,
    `Theseus.Framework.FiniteSequence,`Theseus.Framework.FiniteClient,`Theseus.Framework.FiniteMode,
    `Theseus.Framework.FiniteLink,`Theseus.Framework.FiniteWitness,`StackModel,`StackHeader,
    `StackProgram,`StackClient,`StackProvider,`StackWitness,`StackLink,`StackControls] []
    [``wrongOrder,``staleCodes,``notClosed,``uncovered,``zeroDivisor,``overflowingQuotient]

end BitStack
