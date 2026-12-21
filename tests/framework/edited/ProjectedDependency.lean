import BridgeLink
import tests.framework.KernelDeps

/-! Project the serialized caller-to-method graph *from the installed terms*.
    In particular no site equality, conjunction, witness or rejection theorem
    supplies a missing edge. Compile the same audit in each AB environment. -/
namespace ProjectedDependency
open Lean Theseus.Tests Combined.Install DerivedPair Accumulator.Client.Single

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private structure Row where
  owner : Name
  key : Name
  uses : List Name

/-- Direct body references projected onto the named proof milestones.
The AB executable uses the prefix-linked A implementation. Only B
crosses the field-numbering change in this order. -/
private def path : List Row := [
  ⟨`BridgeLink, ``Consumer.safe, [``Consumer.verified]⟩,
  ⟨`BridgeLink, ``Consumer.verified, [``Consumer.installed]⟩,
  ⟨`BridgeLink, ``Consumer.installed,
    [``Consumer.caller, ``specAB, ``lifeAB, ``stableAB, ``Owner.Native.combinedAB,
      ``active, ``destroyAB, ``declareAB]⟩,
  ⟨`DerivedCombined, ``Consumer.caller, []⟩,
  ⟨`CombinedTotal, ``lifeAB, [``constructAB]⟩,
  ⟨`CombinedTotal, ``constructAB, []⟩,
  ⟨`CombinedTotal, ``stableAB, []⟩,
  ⟨`CombinedMethods, ``specAB, [``prefixA, ``spec]⟩,
  ⟨`CombinedMethods, ``prefixA, []⟩,
  ⟨`AccumulatorMethods, ``spec, [``advanceRule, ``getRule]⟩,
  ⟨`AccumulatorMethods, ``advanceRule, [``stepRun, ``Accumulator.update]⟩,
  ⟨`AccumulatorMethods, ``getRule, [``getRun]⟩,
  ⟨`AccumulatorMethods, ``stepRun, [``field]⟩,
  ⟨`AccumulatorMethods, ``getRun, [``field]⟩,
  ⟨`AccumulatorMethods, ``field, []⟩,
  ⟨`Accumulator, ``Accumulator.update, []⟩,
  ⟨`OwnerBindings, ``Owner.Native.combinedAB, []⟩,
  ⟨`CombinedMethods, ``active, []⟩,
  ⟨`CombinedDeclare, ``declareAB, []⟩,
  ⟨`CombinedMethods, ``destroyAB, [``inverseB, ``LinkedShift.destroy]⟩,
  ⟨`CombinedMethods, ``inverseB, []⟩,
  ⟨`LinkedShift, ``LinkedShift.destroy, [``LinkedShift.toAB, ``Transported.destroy]⟩,
  ⟨`LinkedShift, ``LinkedShift.toAB, [``ShiftTest.mapB, ``Pair.Bindings.combinedAB]⟩,
  ⟨`Shift, ``ShiftTest.mapB, []⟩,
  ⟨`PairBindings, ``Pair.Bindings.combinedAB, []⟩,
  ⟨`Transported, ``Transported.destroy, [``TransportSource.publicB, ``DestroyRegion.enters]⟩,
  ⟨`DestroyRegion, ``DestroyRegion.enters, [``OwnerDestroy.validB]⟩,
  ⟨`TransportSource, ``TransportSource.publicB, [``TransportSource.exactB]⟩,
  ⟨`TransportSource, ``TransportSource.exactB,
    [``TransportSource.localB, ``Theseus.Framework.Transport.method]⟩,
  ⟨`Theseus.Framework.Transport, ``Theseus.Framework.Transport.method,
    [``Theseus.Framework.Transport.Realization.destroy,``Theseus.Framework.Transport.rule]⟩,
  ⟨`Theseus.Framework.Transport, ``Theseus.Framework.Transport.Realization.destroy, []⟩,
  ⟨`Theseus.Framework.Transport, ``Theseus.Framework.Transport.rule, [``Theseus.Framework.Transport.segment]⟩,
  ⟨`Theseus.Framework.Transport, ``Theseus.Framework.Transport.segment, []⟩,
  ⟨`TransportSource, ``TransportSource.localB,
    [``OwnerDestroy.Ready.invoke, ``OwnerDestroy.Ready.teardown, ``OwnerDestroy.retire]⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.invoke, [``OwnerDestroy.Ready.runBody, ``OwnerDestroy.validB]⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.runBody, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.validB, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.teardown, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.retire, []⟩]

/-- Drop binder annotations and reduce immediate applications and lets. The
    second result records what discharged the two Eval.add premises, in order. -/
private def inspectBody (body : Expr) : CoreM (NameSet × List (Option Name × Option Name)) := do
  let mut todo := [body]
  let mut visited : Std.HashSet Expr := {}
  let mut used : NameSet := {}
  let mut adds := []
  while let e :: rest := todo do
    todo := rest
    if visited.contains e then continue
    visited := visited.insert e
    match e with
    | .const n _ => used := used.insert n
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .letE _ _ v b _ => todo := b.instantiate1 v :: todo
    | .app _ _ =>
      if e.isHeadBetaTarget then todo := e.headBeta :: todo
      else
        let fn := e.getAppFn
        let args := e.getAppArgs
        if fn.isConstOf ``Theseus.Logic.Eval.add && args.size ≥ 5 then
          let heads := args.map (·.getAppFn.constName?)
          adds := (heads[args.size-3]!,heads[args.size-2]!) :: adds
        todo := fn :: args.toList ++ todo
    | _ => pure ()
  return (used,adds)

private def term (env : Environment) (n : Name) : CoreM Expr := do
  let some info := env.checked.get.find? n | throwError "missing {n}"
  let some body := info.value? (allowOpaque := true) | throwError "empty {n}"
  return body

/-- Check the installer head and argument slots, including the concrete owner ops. -/
private def dispatch (body : Expr) : CoreM Unit := do
  let args := body.getAppArgs
  let want := #[``specAB,``lifeAB,``stableAB,``Eq.refl,``Eq.refl,
    ``Owner.Native.Installed.ops,``active,``destroyAB,``declareAB]
  unless body.isAppOfArity ``id 14 && args[1]!.isConstOf ``Consumer.caller &&
      (args.extract 5 14).map (·.getAppFn.constName?) == want.map some &&
      ((← inspectBody args[10]!).1.contains ``Owner.Native.combinedAB) do
    throwError "changed projected installation"

/-- The linked step proof must use the same operand order as the translated
    expression. The edited code also needs commutation for the range proof. -/
def checkStep (edited : Bool) : CoreM Unit := do
  let (used,adds) ← inspectBody (← term (← getEnv) ``stepRun)
  let load := some ``Theseus.Framework.Located.read
  let one := some ``Theseus.Framework.methodLiteral
  unless adds == [if edited then (one,load) else (load,one)] &&
      used.contains ``Int.add_comm == edited do
    throwError "stepRun operand derivation disagrees with the selected source"

private def checkOwner (env : Environment) (key owner : Name) : CoreM Unit := do
  let some idx := env.getModuleIdxFor? key | throwError "missing import {key}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == owner do throwError "wrong owner for {key}, found {actual}"

private def checkDirect (key : Name) (used : NameSet) (targets : List Name) : CoreM Unit := do
  for dst in targets do
    unless used.contains dst do throwError "missing direct edge {key} -> {dst}"
  for r in path do
    if used.contains r.key && !targets.contains r.key then
      throwError "extra direct edge {key} -> {r.key}"

private def audit (env : Environment) : CoreM Unit := do
  let keys := path.map (·.key)
  unless keys.Nodup do throwError "duplicate claim"
  let wanted : NameSet := keys.foldl (·.insert ·) {}
  let mut reachable : NameSet := ({} : NameSet).insert ``Consumer.safe
  for row in path do
    unless reachable.contains row.key do throwError "detached claim {row.key}"
    for dst in row.uses do
      unless wanted.contains dst do throwError "unchecked child {dst}"
      reachable := reachable.insert dst
  let mut seen : NameSet := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if wanted.contains n then
        if seen.contains n then throwError "ambiguous proof occurrence {n}"
        seen := seen.insert n
  for row in path do
    checkOwner env row.key row.owner
    unless seen.contains row.key do throwError "no serialized proof for {row.key}"
    checkDirect row.key (← inspectBody (← term env row.key)).1 row.uses
  dispatch (← term env ``Consumer.installed)
  for m in [`DerivedProvider,`DerivedLink,`DerivedResults,`DerivedCompare,
      `tests.framework.invoke.Combined,`tests.framework.invoke.InstallCombined,
      `CombinedRealization,`CombinedResults,`CombinedWitness,`BridgeResults,`BridgeControls,
      `ProjectedOpen,`ProjectedEdit,`ProjectedOriginal,`Reject,`Reselect,`PriorA,`BadClientAB,
      `EditDependency] do
    if env.header.moduleNames.contains m then throwError "unexpected import {m}"
  let banned := [``Consumer.witness,``Theseus.Library.Execution.witness,``Pair.ba,``Pair.clientBA,
    ``Accumulator.advance,``TransportSource.localA,``Transported.seven,`Combined.verify,
    `Combined.Reachable,`Combined.Install.completeAB,`Combined.Install.verifiedAB,`Combined.exactAB,
    `Combined.Native.clientAB,`InvokeCases.CombinedAB,`DerivedPair.constructors,`ContractBridge,
    `Edited,`Pair.priorA,`Pair.badClientAB]
  let inputs := [``Pair.a,``Pair.b,``Pair.ab,``Pair.clientAB]
  checkPass env [``Consumer.safe] banned (keys ++ inputs ++ [``Theseus.Logic.adequacy])
  checkPass env [``Consumer.installed] (``Consumer.safe :: ``Consumer.verified :: banned)
    (keys.drop 2 ++ inputs)
  checkPass env [``Consumer.caller] ([`Combined.Install,`Combined.Native.abChecked,
    `Combined.Declare,`Owner.Native,`Owner.Provider,`Accumulator.concrete,``Pair.a,``Pair.b] ++ banned)
    [``decode,``Shape.cursor,``Shape.history,``Shape.requireOwners,``Combined.Started,
      ``InvokeCases.Sequence.update,``InvokeCases.Sequence.interleave,``InvokeCases.Sequence.observe,
      ``InvokeCases.Region.close,``Owner.Client.send]
  checkPass env [``TransportSource.localB] [``Pair.a,``Pair.ab,``Pair.clientAB] [``Pair.b]
  logInfo m!"projected AB verified {keys.length} reachable declarations and {((path.map (·.uses)).flatten).length} direct edges"

run_cmd Lean.Elab.Command.liftCoreM do
  audit (← getEnv)

/- The reverse shift exists in this exact import graph. An unused local
proof of it must neither supply a missing edge nor change the projection. -/
private def checkLink (expected : List Name) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo thm) := env.checked.get.find? ``LinkedShift.toAB
    | throwError "missing link"
  let some (.thmInfo other) := env.checked.get.find? ``ShiftTest.mapA
    | throwError "missing other shift"
  let body := Expr.letE `unused other.type (mkConst other.name) thm.value false
  checkDirect thm.name (← inspectBody body).1 expected

run_cmd Lean.Elab.Command.liftCoreM do
  checkLink [``ShiftTest.mapB, ``Pair.Bindings.combinedAB]

/-- error: missing direct edge LinkedShift.toAB -> ShiftTest.mapA -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkLink [``ShiftTest.mapA]

/-- error: extra direct edge LinkedShift.toAB -> ShiftTest.mapB -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkLink [``Pair.Bindings.combinedAB]

/-- error: wrong owner for OwnerDestroy.Ready.invoke, found OwnerDestroy -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkOwner (← getEnv) ``OwnerDestroy.Ready.invoke `TransportSource

/-- error: [DerivedPair.Consumer.installed] depends on forbidden OwnerDestroy.Ready.runBody -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkPass (← getEnv) [``Consumer.installed] [``OwnerDestroy.Ready.runBody] []

/-- error: missing direct edge DerivedPair.Consumer.installed -> DerivedPair.Consumer.caller -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let some (.thmInfo thm) := env.checked.get.find? ``Consumer.caller | throwError "absent caller"
  let hidden := Expr.letE `unused thm.type (mkConst thm.name) (mkConst ``Consumer.installed) false
  checkDirect ``Consumer.installed (← inspectBody hidden).1 [``Consumer.caller]

open Combined.Native Theseus.Framework

/-- Reject a different realization of either method at the same spelling. -/
theorem linked :
    Pair.clientAB.funcs[1]? = some ab.advance.fn ∧
    Pair.clientAB.funcs[15]? = some ab.destroy.fn ∧
    ab.advance.fn = Accumulator.advanceDef.fn ∧
    ab.destroy.fn = ShiftTest.bShifted.fn :=
  ⟨abChecked.advanceAt,abChecked.destroyAt,rfl,rfl⟩

def readAt (side : Nat) : Option (String × String) := do
  let .expr (.member i _ key) ←
    (Occurrence.Node.stmt ab.advance.fn.body).atPath [0,1,0,1,side,0] | none
  return (key,i.atLoc)

#print axioms linked
#print axioms Consumer.caller
#print axioms Consumer.installed
#print axioms Consumer.safe
end ProjectedDependency
