import EntryResults
import BoundaryControls
import tests.framework.PackageScope

open Lean Theseus Logic Framework Framework.Finite Tests

#print axioms PublicEntry.begin
#print axioms PublicEntry.unique
#print axioms AwardCase.caller
#print axioms StackCase.caller
#print axioms Boundary.crossed
#print axioms AwardCase.linked
#print axioms StackCase.linked
#print axioms AwardCase.result
#print axioms StackCase.result

private def publicImports (env : Environment) (root : Name) (localInputs : List Name) : CoreM Unit := do
  let mut work := [root]
  let mut seen : NameSet := {}
  while let m :: rest := work do
    work := rest
    if seen.contains m then continue
    seen := seen.insert m
    unless m == root || localInputs.contains m ||
        [`Lean,`Std,`Init,`Lake,`Qq,`Batteries,`Iris,`Theseus].any (·.isPrefixOf m) do
      throwError "{root} imports foreign source {m}"
    if [`Theseus.Applications,`Theseus.Trial,`Theseus.Framework.FiniteMode,
        `Theseus.Framework.FiniteLink,`Theseus.Framework.FiniteSequence,
        `Theseus.Framework.FiniteWitness].any (·.isPrefixOf m) ||
        ((`Theseus.Library).isPrefixOf m && m != `Theseus.Library.Tutorial.Contract) then
      throwError "{root} imports implementation {m}"
    let some idx := env.header.moduleNames.idxOf? m | throwError "unknown module {m}"
    for imp in env.header.moduleData[idx]!.imports do work := imp.module :: work
  for m in `Theseus.Framework.PublicEntry :: localInputs do
    unless seen.contains m do throwError "missing {m} in {root}"

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  publicImports env `AwardOpen [`AwardBody,`Theseus.Framework.Client,`Theseus.Library.Tutorial.Contract]
  publicImports env `StackOpen [`StackBody,`OpenModel,`Theseus.Framework.FiniteClient]
  checkPackage env [`AwardOpen,`AwardBody,`StackOpen,`StackBody,`OpenModel,`StackProgram,`StackHeader,
    `OpenProvider,`EntryLink,`OpenWitness,`AwardInstall,`StackInstall,`EntryResults,`BoundaryControls]
    [``AwardCase.result,``StackCase.result,``Boundary.crossed]
  checkParts env [`Theseus.Framework.PublicEntry] [`BitStack,`StackCase,`AwardCase,`Theseus.Library.Tutorial]
    [``PublicEntry.begin,``PublicEntry.unique]
  let hidden := [``BitStack.witness,``Library.Tutorial.witness,``initial_sound,``run]
  let forbidden := [``BitStack.program,``BitStack.header,``BitStack.operations,``Library.Tutorial.program,
    ``Library.Tutorial.library,``Applications.award,``Provider.expose] ++ hidden
  let uses := [``PublicEntry.begin,``Source.Main.begin,``Source.Main.call,``Source.Finish.ret]
  checkPass env [``AwardCase.caller] (`BitStack :: forbidden)
    ([``AwardCase.body,``Library.Tutorial.Spec] ++ uses)
  checkPass env [``StackCase.caller] (`Theseus.Library.Tutorial :: forbidden)
    ([``StackCase.body,``Interface,``BitStack.api,``Source.Resume.call] ++ uses)
  checkPass env [``Boundary.crossed] forbidden [``PublicEntry.unique,``AwardCase.body,``StackCase.body]
  checkPass env [``AwardCase.linked] hidden
    [``Applications.award,``AwardCase.caller,``Library.Tutorial.program,``Library.Tutorial.library]
  checkPass env [``StackCase.linked] hidden
    [``BitStack.operations,``StackCase.caller,``BitStack.program,``Certified.project,``Provider.owned,``ExactEntry.mk]
  checkPass env [``AwardCase.result] [``BitStack.witness] [``AwardCase.linked,``Library.Tutorial.witness,``VerifiedMain.only]
  checkPass env [``StackCase.result] [``Library.Tutorial.witness] [``StackCase.linked,``BitStack.witness,``Certified.exactResult]
