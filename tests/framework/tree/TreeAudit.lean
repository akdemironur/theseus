import TreeDiagnostic
import tests.framework.AuditModules

namespace Theseus.Tests.TreeAudit
open Lean Framework

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let privateProofs := [`Theseus.Tests.TreeWitness,`Theseus.Tests.TreeDiagnostic,
      `Theseus.Library.Execution,`Theseus.initial_sound]
  let caller := [``TreeCaller.caller,``Buffer.Caller.Main.array,``Buffer.Caller.ClientPlan.call,
    ``Buffer.Caller.finish,``Buffer.Caller.cleanup,``Logic.Indexed.retire_array]
  let model := [``TreeBody.implementWith,``Buffer.implement,``Buffer.invoke,``Buffer.leave,
    ``Buffer.Runs.branch,``Buffer.Runs.write,``Buffer.Runs.annotate,``Tree.Valid.visit,
    ``Tree.Located.read,``Tree.remove,``Tree.insert,``Tree.finish]
  checkPass env [``TreeCaller.caller]
    (privateProofs ++ [`Theseus.Tests.TreeBody,`Theseus.Tests.TreeInput.library,
      `Theseus.Tests.TreeLink,`Theseus.Framework.Buffer.implement]) caller
  checkPass env [``TreeBody.implementation]
    (privateProofs ++ [`Theseus.Tests.TreeCaller,`Theseus.Tests.TreeInput.program,
      `Theseus.Framework.Tree.automatic]) (model ++ [``Tree.explicit])
  checkPass env [``TreeBody.optIn]
    (privateProofs ++ [`Theseus.Tests.TreeCaller,`Theseus.Tests.TreeInput.program,
      `Theseus.Framework.Tree.explicit]) (model ++ [``Tree.automatic,``Tree.inferred,``Tree.threshold])
  checkPass env [``TreeLink.only,``TreeLink.safe] privateProofs
    (caller ++ model ++ [``TreeLink.linked,``TreeLink.verified,``TreeLink.inferred,``Logic.adequacy])
  checkPass env [``TreeWitness.path,``TreeDiagnostic.repeated]
    [`Theseus.Tests.TreeCaller,`Theseus.Tests.TreeBody,`Theseus.Tests.TreeLink,
      `Theseus.Framework.Tree,`Theseus.Logic.adequacy] [``initial_sound,``Library.Execution.witness]
  checkModules env [`Theseus.Framework.Tree,`Theseus.Framework.TreeStack,
    `Theseus.Framework.TreeContract,`Theseus.Framework.TreeMeasure,
    `TreeLibrary,`TreeProgram,`TreeShared,`TreeBody,`TreeCaller,`TreeLink,`TreeWitness,
    `TreeDiagnostic] [] (model ++ caller ++ [``TreeBody.path,``Tree.forward,``Tree.unique,
      ``Tree.apart,``Tree.children,``Tree.rootRank,``Tree.same,``TreeDiagnostic.stillLinked,
      ``TreeDiagnostic.inputs,``TreeDiagnostic.change,``TreeDiagnostic.location,
      ``TreeDiagnostic.invalid,``TreeDiagnostic.badRank,``TreeDiagnostic.empty,
      ``TreeDiagnostic.mismatch,``TreeDiagnostic.exactResult])

end Theseus.Tests.TreeAudit
