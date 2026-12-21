import MixIteratorLinks
import tests.framework.AuditParts
import JoinIteratorLink

namespace IteratorJoin.Mix
open Lean Theseus Tests Framework

#print axioms runEager
#print axioms linkEager
#print axioms runReplay
#print axioms linkReplay
#print axioms runStructural
#print axioms linkStructural
#print axioms runNormalized
#print axioms linkNormalized
#print axioms runNamed
#print axioms linkNamed
#print axioms runJoin
#print axioms linkJoin
#print axioms runCheckedShare
#print axioms linkCheckedShare
#print axioms runSharedJoin
#print axioms linkSharedJoin
#print axioms runAll
#print axioms linkAll
#print axioms wrongIndex
#print axioms Observed.noLostAlternative
#print axioms Observed.wrongIndex
#print axioms Observed.noSilentPublication

private def variants : List (Name × Name × Name) := [
  (`MixIteratorEager,``runEager,``linkEager),
  (`MixIteratorReplay,``runReplay,``linkReplay),
  (`MixIteratorStructural,``runStructural,``linkStructural),
  (`MixIteratorNormalized,``runNormalized,``linkNormalized),
  (`MixIteratorNamed,``runNamed,``linkNamed),
  (`MixIteratorJoin,``runJoin,``linkJoin),
  (`MixIteratorCheckedShare,``runCheckedShare,``linkCheckedShare),
  (`MixIteratorSharedJoin,``runSharedJoin,``linkSharedJoin),
  (`MixIteratorAll,``runAll,``linkAll)]

private def count (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => count key f + count key a
  | .lam _ t b _ | .forallE _ t b _ => count key t + count key b
  | .letE _ t v b _ => count key t + count key v + count key b
  | .mdata _ t | .proj _ _ t => count key t
  | _ => 0

private def inspectImports (env : Environment) (owner : Name) (certificate replay share : Bool) :
    CoreM Unit := do
  let mut imports : Std.HashMap Name (List Name) := {}
  for n in env.header.moduleNames, d in env.header.moduleData do
    imports := imports.insert n (d.imports.toList.map (·.module))
  let some init := imports[owner]? | throwError "absent arm {owner}"
  let mut todo := init
  let mut seen : NameSet := {}
  while let n :: more := todo do
    todo := more
    if seen.contains n then continue
    if variants.any (fun v => v.1 == n) || [`MixIteratorLinks,`JoinIteratorLink,
        `JoinIteratorCompare,`Theseus.Library.Mini.Implementation,
        `Theseus.Library.Mini.Links].contains n then throwError "{owner} sees {n}"
    let some ps := imports[n]? | throwError "absent import {n}"
    todo := ps ++ todo
    seen := seen.insert n
  unless seen.contains `MixIteratorCut == certificate &&
      seen.contains `Theseus.Framework.Reconstruction == replay &&
      seen.contains `Theseus.Framework.Normalize == share do
    throwError "different strategy imports at {owner}"
  logInfo m!"iterator-imports {owner} {seen.toList.length}"

set_option maxHeartbeats 18000000
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let same := (← getConstInfo ``runEager).type
  let installed := (← getConstInfo ``linkedSaved).type
  let old := [``joined,``withSaved,``linkedSaved,``IteratorJoin.linked,
    `Theseus.Framework.Normalize,`Theseus.Framework.VC.Reconstruction]
  let implementation := [``Library.Mini.implementation,``Library.Mini.linked,``Library.Mini.concrete]
  let common := [``finish,``Take.rule,``Logic.Indexed.Rule.frame,``grown,``kept,
    ``invoke,``Logic.Indexed.wp_call2,``Library.Mini.Caller.Observation.size,
    ``Observed.sameSlot,``Observed.preserved,``Observed.expired,``Observed.noDereference]
  let packets := [``Join.split,``Join.bind,``Join.Edge.inject]
  let selected := [``extract,``Separation.atTarget,``Separation.sound,``Separation.partition]
  for (owner,proof,link) in variants do
    let .thmInfo v ← getConstInfo proof | throwError "missing {proof}"
    unless v.type.equal same && Kernel.isDefEqGuarded env {} installed (← getConstInfo link).type do
      throwError "changed judgment at {proof}"
    let checked := [``runStructural,``runCheckedShare,``runAll].contains proof
    let packet := [``runJoin,``runSharedJoin,``runAll].contains proof
    let replay := [``runReplay,``runAll].contains proof
    let share := [``runNormalized,``runCheckedShare,``runSharedJoin,``runAll].contains proof
    let named := proof == ``runNamed
    inspectImports env owner checked replay share
    unless count ``readSize v.value == (if named then 2 else if packet then 1 else 0) &&
        count ``Library.Mini.Caller.Observation.size v.value == (if named || packet then 0 else 2) &&
        count ``grown v.value == 1 && count ``kept v.value == 1 do
      throwError "unexpected tail multiplicity at {proof}"
    let reject := old ++ (variants.filter (·.1 != owner)).map (·.2.1) ++
      (if packet then [] else packets) ++ (if named || packet then [] else [``readSize]) ++
      (if checked then [``Mix.gather] else selected)
    let require := common ++ (if packet then packets else []) ++
      (if named || packet then [``readSize] else []) ++ (if checked then selected else [``Mix.gather])
    checkPass env [proof] (implementation ++ reject) require
    checkPass env [link] reject ([proof,``canonical,``Library.Mini.implementation,``Library.Mini.linked] ++ require)
  checkParts env ([`MixIteratorCore,`MixIteratorCut,`MixIteratorInline] ++ variants.map Prod.fst)
    (implementation ++ old) (variants.map (·.2.1) ++ [``wrongIndex])
  checkModules env [`MixIteratorLinks] old (variants.map (·.2.2))

end IteratorJoin.Mix
