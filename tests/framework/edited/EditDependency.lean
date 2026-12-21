import tests.framework.invoke.InstallCombined
import tests.framework.KernelDeps

/-! Run unchanged against either installation. Measure the route from the
generated safety theorem to the two method implementations. A declaration
in an unrelated worker, a mention in a statement or a second occurrence
of the same name cannot supply one of these edges. -/
namespace Edited.Dependency
open Lean Theseus.Tests Combined.Install InvokeCases Accumulator.Client.Single

private structure Row where
  owner : Name
  key : Name
  uses : List Name

/-- Direct body references projected onto the named proof milestones.
The AB executable uses the prefix-linked A implementation. Only B
crosses the field-numbering change in this order. -/
private def path : List Row := [
  ⟨`tests.framework.invoke.InstallCombined, ``CombinedAB.safe, [``CombinedAB.verified]⟩,
  ⟨`tests.framework.invoke.InstallCombined, ``CombinedAB.verified, [``CombinedAB.installed]⟩,
  ⟨`tests.framework.invoke.InstallCombined, ``CombinedAB.installed,
    [``CombinedAB.caller, ``specAB, ``lifeAB, ``stableAB, ``Owner.Native.combinedAB,
      ``active, ``destroyAB, ``declareAB]⟩,
  ⟨`tests.framework.invoke.Combined, ``CombinedAB.caller, []⟩,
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
  ⟨`Theseus.Framework.Transport, ``Theseus.Framework.Transport.method, []⟩,
  ⟨`TransportSource, ``TransportSource.localB,
    [``OwnerDestroy.Ready.invoke, ``OwnerDestroy.Ready.teardown, ``OwnerDestroy.retire]⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.invoke, [``OwnerDestroy.Ready.runBody, ``OwnerDestroy.validB]⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.runBody, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.validB, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.Ready.teardown, []⟩,
  ⟨`OwnerDestroy, ``OwnerDestroy.retire, []⟩]

/-- Inspect the body alone. Skip binder annotations and discard unused
lets and arguments of immediate lambda applications. This measures the
syntax of this particular proof after those reductions. -/
private def direct (body : Expr) : CoreM NameSet := do
  let mut todo := [body]
  let mut visited : Std.HashSet Expr := {}
  let mut used : NameSet := {}
  while let e :: rest := todo do
    todo := rest
    if visited.contains e then continue
    visited := visited.insert e
    match e with
    | .const n _ => used := used.insert n
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .letE _ _ v b _ => todo := b.instantiate1 v :: todo
    | .app f a =>
      if e.isHeadBetaTarget then todo := e.headBeta :: todo
      else todo := f :: a :: todo
    | _ => pure ()
  return used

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
  let mut reachable : NameSet := ({} : NameSet).insert ``CombinedAB.safe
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
    let some info := env.checked.get.find? row.key | throwError "missing {row.key}"
    let some body := info.value? (allowOpaque := true) | throwError "empty {row.key}"
    checkDirect row.key (← direct body) row.uses
  let banned := [``CombinedAB.witness, ``Theseus.Library.Execution.witness, ``Pair.ba,
    ``Pair.clientBA, ``Accumulator.advance, ``TransportSource.localA, ``Transported.seven,
    `Combined.verify, `Combined.Reachable, `Combined.Install.completeAB]
  checkPass env [``CombinedAB.safe] banned (keys ++ [``Pair.a, ``Pair.b, ``Pair.ab,
    ``Pair.clientAB, ``Theseus.Framework.Transport.segment, ``Theseus.Logic.adequacy])
  checkPass env [``TransportSource.localB] [``Pair.a, ``Pair.ab, ``Pair.clientAB] [``Pair.b]

set_option maxHeartbeats 12000000 in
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
  checkDirect thm.name (← direct body) expected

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

end Edited.Dependency
