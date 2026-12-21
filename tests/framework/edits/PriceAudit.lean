import BindingPrice
import FactPrice
import tests.framework.KernelDeps

/-! Outside the measured commands, apply each checked map at the same linked
    destructor. Compare the five measured endpoints and inspect the data flow
    of the two independent source reads in the installed proofs. -/
noncomputable section
namespace PriceAudit
open Theseus Theseus.Framework Theseus.Framework.Revalidate Theseus.Framework.Dependencies
open Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Tests
open Iris Iris.BI
local bi (IProp CppGF)

def Linked : Prop :=
  ∀ {m : Memory} {u : Unique.Site} {h : Unique.Holding} (γ : GName) (vs : Stack) (k : Code),
    OwnerDestroy.Supports m u (Unique.targetOf h) → m.blocks.size + 1 ≤ 2^31 →
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (ShiftTest.b.action.memory m)) (ShiftTest.b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = TransportSource.entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (ShiftTest.b.action.memory m) out⌝))

theorem bindingLink : Linked :=
  fun γ vs k support room => Transported.destroy BindingPrice.mapped γ vs k support room

theorem factLink : Linked :=
  fun γ vs k support room => Transported.destroy FactPrice.mapped γ vs k support room

#print axioms bindingLink
#print axioms factLink

open Lean
private def proof (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo t) := (← getEnv).checked.get.find? n
    | throwError "missing checked proof {n}"
  return t

/-- Descend only into values, opening local lets and beta redexes. Look
    for a unique saturated application, then follow an exact chain of
    arguments counted from the right. Types and discarded lets do not count. -/
private def follow (root : Name) (edges : List (Name × Nat)) (leaf : Name) : CoreM Unit := do
  let mut current := (← proof root).value
  for (head, pos) in edges do
    let arity := (← getConstInfo head).type.getForallArity
    unless 0 < pos && pos ≤ arity do throwError "bad position {pos} at {head}"
    let mut todo := [current]
    let mut visited : Std.HashSet Lean.Expr := {}
    let mut found : Option Lean.Expr := none
    while let e :: more := todo do
      todo := more
      if visited.contains e then continue
      visited := visited.insert e
      match e with
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
      | .letE _ _ v b _ => todo := b.instantiate1 v :: todo
      | .app f a =>
        if e.isHeadBetaTarget then
          todo := e.headBeta :: todo
          continue
        if e.isAppOfArity head arity then
          let arg := e.getAppArgs[arity-pos]!.consumeMData
          if found.any (!·.equal arg) then throwError "ambiguous argument {pos} of {head} in {root}"
          found := some arg
        todo := f :: a :: todo
      | _ => pure ()
    let some arg := found | throwError "unused {head} in {root}"
    current := arg
  unless current.getAppFn.constName? == some leaf do
    throwError "wrong source in {root}, expected {leaf}, saw {current.getAppFn.constName?}"

private def owned (env : Environment) (module : Name) (roots : List Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if roots.contains n then
        if seen.contains n then throwError "duplicate producer {n}"
        seen := seen.insert n
  for n in roots do
    let some i := env.getModuleIdxFor? n | throwError "missing producer {n}"
    unless seen.contains n && env.header.moduleNames[i.toNat]! == module do
      throwError "wrong producer of {n}"

private def arm (env : Environment) (fact : Bool) : CoreM Unit := do
  let name := if fact then `FactPrice else `BindingPrice
  let other := if fact then `BindingPrice else `FactPrice
  let origin := name ++ `origin
  let mapped := name ++ `mapped
  let capture := name ++ `capture
  let dispatch := name ++ `dispatch
  let rejectMap := name ++ `rejectMap
  let rejectReplay := name ++ `rejectReplay
  let linked := if fact then ``factLink else ``bindingLink
  owned env name [origin,mapped,capture,dispatch,rejectMap,rejectReplay]
  let blocked := [other,`Shared,`SharedIdentity,`Direct,``ShiftTest.mapB,``LinkedShift.toAB,
    ``LinkedShift.destroy,`Theseus.run,`Theseus.initial_sound,``OwnerReset.Replay.parent,
    `OwnerReset.Replay.deletedBody,``Pair.Rejection.destructorChange] ++
    (if fact then [] else [`Theseus.Framework.Dependencies])
  let check := fun n deny need => checkPass env [n] (blocked ++ deny) need
  let binding := if fact then [(``Fact.binding,1)] else []
  let useOrigin := fun root path => follow root (path ++ binding) origin
  check origin [mapped,capture,dispatch,rejectMap,rejectReplay]
    ([``Binding.fresh,``Pair.b] ++ if fact then [``Dependencies.declaration] else [])
  check mapped [capture,dispatch,rejectMap,rejectReplay,``Transported.destroy]
    [origin,``Transport.Shift.Checked.link,``Pair.Bindings.combinedAB,``Pair.clientAB]
  useOrigin mapped [(``Transport.Shift.Checked.link,2),(``Transport.Shift.Checked.mk,8),
    (``Transport.Realization.mk,8)]
  check linked [capture,dispatch,rejectMap,rejectReplay]
    [mapped,origin,``Transported.destroy,``TransportSource.localB,``DestroyRegion.enters]
  follow linked [(``Transported.destroy,6)] mapped
  check capture ([mapped,dispatch,rejectMap,rejectReplay] ++ if fact then [] else [origin])
    ([``OwnerReset.Replay.fixed,``Pair.editB] ++
      if fact then [origin,``Fact.matches,``Reads.capture,``Fact.refresh] else [``Plan.Matches.mk])
  if fact then follow capture [(``Fact.matches,1),(``Fact.refresh,2)] origin
  check dispatch [mapped,rejectMap,rejectReplay]
    [origin,capture,``Plan.coverage,``Binding.Holds.destroyStep]
  follow dispatch [(``Plan.coverage,1),(``Plan.Matches.reads,1)] capture
  useOrigin dispatch [(``Binding.Holds.destroyStep,8)]
  if fact then follow dispatch [(``Binding.Holds.destroyStep,7),(``Fact.refresh,2)] origin
  check rejectMap [mapped,capture,dispatch,rejectReplay]
    [origin,``Pair.Rejection.leaky,``Transport.Realization,``Binding.Holds.exactRead]
  useOrigin rejectMap [(``Eq.symm,1),(``Binding.Holds.exactRead,1)]
  check rejectReplay [mapped,capture,dispatch,rejectMap]
    [origin,``Pair.Rejection.leaky,``Binding.Holds.first]
  follow rejectReplay [(``Binding.Holds.first,1),
    if fact then (``Fact.refresh,2) else (``Binding.Holds.exactRead,1)] origin
  logInfo m!"verified {name} producer, mapped consumer, capture, dispatch and both failures"

set_option maxHeartbeats 14000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [`mapped,`capture,`dispatch,`rejectMap,`rejectReplay] do
    let a ← proof (`BindingPrice ++ n)
    let b ← proof (`FactPrice ++ n)
    unless a.levelParams == b.levelParams && a.type.equal b.type do
      throwError "different endpoint {a.name} and {b.name}"
    logInfo m!"equal statements {a.name} and {b.name}"
  arm env false
  arm env true
end PriceAudit
