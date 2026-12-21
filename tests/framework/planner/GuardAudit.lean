import GuardControls
import GuardResults
import tests.framework.AuditParts

/-! Check each route in isolation, then examine complete module payloads.
    Count direct uses in the proof terms independently of the trace. -/
namespace GuardAudit
open Lean Theseus Tests Framework Framework.Automatic

private def barrier (env : Environment) (roots blocked : List Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while let mod :: rest := todo do
    todo := rest
    if seen.contains mod then continue
    if blocked.contains mod then throwError "{roots} imported {mod}"
    seen := seen.insert mod
    let some i := env.header.moduleNames.idxOf? mod | throwError "missing import {mod}"
    for dep in env.header.moduleData[i]!.imports do todo := dep.module :: todo

private def count (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => count key f + count key a
  | .lam _ t b _ | .forallE _ t b _ => count key t + count key b
  | .letE _ t v b _ => count key t + count key v + count key b
  | .mdata _ t | .proj _ _ t => count key t
  | _ => 0

private def uses (root : Name) (expected : List (Name × Nat)) : CoreM Unit := do
  let .thmInfo thm ← getConstInfo root | throwError "expected theorem {root}"
  for (key,n) in expected do
    let actual := count key thm.value
    unless n == actual do throwError "{root} used {key} {actual} times, expected {n}"
    logInfo m!"{root} uses {key} {n} times"

private def arms : List (Name × Name × List Name) :=
  [(`manual,`manualLink,[`byHand]), (`scan,`scanLink,[`byScan]),
   (`ordered,`orderedLink,[`byOrder]), (`client,`complete,[`extract,`restore])]

private def old : List Name :=
  [`GateJoin,`Campaign.client,`Campaign.verified,`Campaign.witness,
   ``Applications.Owning.get,``Applications.Lists.pop,`Theseus.Library.Unique.Client,
   `Theseus.Library.IntList.Client,`Theseus.Library.IntList.Caller,`Theseus.Library.Unique.Caller]

private def witness : List Name :=
  [``Theseus.run,``OutcomeOf,``initial_sound,``Logic.adequacy,``AllocationTrace.record,
   ``GuardMove.witness,``GuardPop.witness,``GuardMove.disposal,``GuardPop.disposal]

private def routes (env : Environment) (family other provider : Name)
    (need : List Name) : CoreM Unit := do
  let localRoots := arms.flatMap fun (c,l,cs) => (c :: l :: cs).map (family ++ ·)
  let publicType := (← getConstInfo (family ++ `client)).type
  let closedType := (← getConstInfo (family ++ `complete)).type
  for (arm,link,cuts) in arms do
    let client := family ++ arm
    let installed := family ++ link
    unless (← getConstInfo client).type.equal publicType &&
        (← getConstInfo installed).type.equal closedType do
      throwError "changed endpoint {client} or {installed}"
    let selected := cuts.map (family ++ ·)
    let excluded := localRoots.filter fun n => n != client && n != installed && !selected.contains n
    let blocked := old ++ witness ++ excluded ++ [other]
    let common := need ++ selected ++ [family ++ `routed,``Take.rule,``Right.short,``Right.more,
      ``Automatic.Expression.gate,``Run.branch,``Run.inner]
    let required := if arm == `manual then common else ``Take.restore :: common
    checkPass env [client] (blocked ++ [installed,`Theseus.Applications.Owner,`Theseus.Applications.Nodes])
      required
    checkPass env [installed] blocked (client :: provider :: (family ++ `header) :: required)
    logInfo m!"matched {client} and {installed}"
  checkPass env [family ++ `byHand] [``Take.restore,``Take.regroup] []
  checkPass env [family ++ `byScan] [``Take.regroup] [``Take.restore]
  checkPass env [family ++ `byOrder] [] [``Take.regroup,``Take.restore]
  checkPass env [family ++ `restore] [] [``Take.regroup,``Take.restore]
  checkPass env [family ++ `verified] (old ++ witness)
    [family ++ `complete,``Automatic.Complete.verified]
  checkPass env [family ++ `answer] old [family ++ `verified,family ++ `witness]

set_option maxHeartbeats 12000000
run_meta do
  let env ← getEnv
  let retired := [`JoinOwner,`JoinOwnerLink,`JoinOwnerWitness,`Open,`Link,`Witness,
    `Theseus.Library.Unique.Client,`Theseus.Library.Unique.Methods,`Theseus.Library.Unique.Link,
    `Theseus.Library.Unique.Implementation,`Theseus.Library.Unique.Results,
    `Theseus.Library.IntList.Client,`Theseus.Library.IntList.ClientSyntax,`Theseus.Library.IntList.ClientScript,
    `Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Methods,`Theseus.Library.IntList.Trace,
    `Theseus.Library.IntList.Link,`Theseus.Library.IntList.Results,`Theseus.Applications.ChainLink]
  let openParts := [`GuardMove,`GuardPop,`GuardAlternatives,`GuardControls]
  let concrete := [`Theseus.Applications.Owner,`Theseus.Applications.ChainAPI,
    `Theseus.Library.Unique.Library,`Theseus.Library.Unique.Layout,`Theseus.Library.Unique.Record,
    `Theseus.Library.IntList.Library,`Theseus.Library.IntList.View,
    `Theseus.Library.IntList.Representation,`Theseus.Library.IntList.Program]
  barrier env openParts (retired ++ concrete ++ [`GuardLink,`GuardResults,`GuardWitness,
    `Theseus.Applications.OwnerRegistration,`Theseus.Applications.ChainCallerRegister])
  barrier env [`GuardWitness] (retired ++ concrete ++ openParts ++ [`GuardLink,`GuardResults])
  barrier env [`GuardLink] (retired ++ [`GuardWitness,`GuardResults])
  uses ``GuardMove.routed [(``GuardMove.observeGet,3),(``Right.short,1),(``Right.more,1)]
  uses ``GuardPop.routed [(``Applications.Lists.empty,2),(``GuardPop.consume,1),
    (``Right.short,2),(``Right.more,1)]
  uses ``GuardMove.restore [(``Take.restore,1)]
  uses ``GuardPop.restore [(``Take.restore,2)]

run_meta do
  routes (← getEnv) `GuardMove `GuardPop ``Applications.Owner.implementation
    [``Campaign.program,``Library.Unique.Spec,``GuardMove.lend,``GuardMove.observeGet,
     ``Applications.Owning.move,``Applications.Owning.cleanup,``Automatic.Local.literalInt]

run_meta do
  routes (← getEnv) `GuardPop `GuardMove ``Applications.Nodes.implementation
    [``GuardPop.program,``Library.IntList.Spec,``GuardPop.lendCell,``GuardPop.lendOutput,
     ``GuardPop.consume,``Table.perm,``Frame.update,``Applications.Lists.discharge,
     ``Applications.Lists.empty,``Automatic.Expression.negate]

run_meta do
  let env ← getEnv
  for f in [`GuardMove,`GuardPop] do
    checkPass env [f ++ `witness,f ++ `disposal]
      [``Logic.wp,``Logic.VerifiedMain,``Logic.Segment,`Theseus.Applications.Owner,`Theseus.Applications.Nodes]
      [``Library.Execution.completed,``AllocationTrace.Projection,``OutcomeOf]
  checkParts env [`GuardMove,`GuardPop,`GuardAlternatives,`GuardControls,`GuardLink,
      `GuardWitness,`GuardResults] old
    [``GuardMove.rejectCharged,``GuardMove.rejectCopy,``GuardPop.unchanged,
     ``GuardPop.consumed,``GuardPop.noReturn,``GuardPop.outputOnlyOnce,
     ``GuardMove.rejectThree,``GuardPop.rejectSecond]
end GuardAudit
