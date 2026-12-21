import SeekClientLink
import Theseus.Applications.SeekWitness
import tests.framework.AuditModules

/-! Only this layer joins the new safety results with independently
    imported reachability. The historical provider and result modules
    are absent here. -/
namespace Theseus.Tests.SeekSchema.Client
open Lean Applications.SeekClient Library.Search

theorem exactPointer (o : Outcome) : OutcomeOf pointer o ↔ o = .normal 1 :=
  ⟨verifiedPointer.only, fun h => h.symm ▸ witnessPointer⟩

theorem exactCursor (o : Outcome) : OutcomeOf cursor o ↔ o = .normal 2 :=
  ⟨verifiedCursor.only, fun h => h.symm ▸ witnessCursor⟩

theorem exactGuarded (o : Outcome) : OutcomeOf guardedProgram o ↔ o = .normal 0 :=
  ⟨verifiedGuarded.only, fun h => h.symm ▸ witnessGuarded⟩

#print axioms exactPointer
#print axioms exactCursor
#print axioms exactGuarded

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for old in [`Theseus.Applications.SeekLink, `Theseus.Applications.SeekResults,
      `Theseus.Applications.SeekOriginalLink, `Theseus.Applications.Seek.Implementation,
      `Theseus.Applications.Seek.ImplementationAt, `Theseus.Library.Search.Implementation,
      `Theseus.Library.Search.Link, `Theseus.Library.Search.Results] do
    if env.header.moduleNames.contains old then throwError "unexpected provider {old}"
  let previous := [`Theseus.Applications.Seek.implementation, `Theseus.Applications.Seek.implementationAt,
    `Theseus.Library.Search.implementation, `Theseus.Tests.SeekSchema.Controls]
  let reach := [``witnessPointer, ``witnessCursor, ``witnessGuarded, ``Library.Execution.witness]
  let applications := [``contract, ``success, ``expand, ``recover, ``realize,
    ``Applications.Seek.selectedAt, ``Framework.Algorithm.Checked.link, ``Applications.Seek.genericAt]
  let role := fun (program selection link caller verified safe witness exactResult : Name) => do
    let applied := mkApp (mkConst caller)
      (mkApp3 (mkConst ``contract) (mkConst program) (mkConst link) (mkConst selection))
    let some (.thmInfo result) := env.checked.get.find? verified
      | throwError "missing linked theorem {verified}"
    unless result.value.equal applied do throwError "different provider or selection at {verified}"
    checkPass env [caller] (previous ++ reach ++ applications ++ [link]) [program]
    checkPass env [verified] (previous ++ reach) (link :: caller :: applications)
    checkPass env [safe] (previous ++ reach) [verified, ``Logic.VerifiedMain.normal, ``Logic.adequacy]
    checkPass env [witness] (previous ++ applications ++ [caller, verified, safe])
      [program, ``Library.Execution.witness]
    checkPass env [exactResult] previous [verified, witness, ``Logic.VerifiedMain.only]
  role ``pointer ``Selection.int4 ``linkPointer ``pointerCaller ``verifiedPointer
    ``safePointer ``witnessPointer ``exactPointer
  role ``cursor ``Selection.uint2 ``linkCursor ``cursorCaller ``verifiedCursor
    ``safeCursor ``witnessCursor ``exactCursor
  role ``guardedProgram ``Selection.uint4 ``guardedLink ``guardedCaller ``verifiedGuarded
    ``safeGuarded ``witnessGuarded ``exactGuarded
  checkModules env [`SeekClientLink] (previous ++ reach)
    [``verifiedPointer, ``verifiedCursor, ``verifiedGuarded, ``contract]

end Theseus.Tests.SeekSchema.Client
