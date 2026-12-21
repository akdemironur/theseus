import Direct
import Shared
import SharedIdentityDirect
import SharedIdentity

/-! Test the identity of the actual fact arguments separately from the
endpoint, assumption and transitive dependency checks. -/
namespace SharedIdentity.Audit
open Lean Theseus.Tests Theseus.Framework Theseus.Framework.Dependencies
open Theseus.Framework.Revalidate

private def proof (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo thm) := (← getEnv).checked.get.find? n
    | throwError "missing theorem {n}"
  return thm

/-- Only direct applications in the body count. Strip local definitions and
head beta redexes. Skip annotations and unused arguments. For the indicated
argument from the right, require one unambiguous declaration head. -/
private def argument (root head : Name) (pos : Nat) : CoreM Name := do
  let arity := (← getConstInfo head).type.getForallArity
  unless 0 < pos && pos ≤ arity do throwError "invalid argument for {head}"
  let mut todo := [(← proof root).value]
  let mut visited : Std.HashSet Expr := {}
  let mut found : Option Name := none
  while let e :: rest := todo do
    todo := rest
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
        let some name := arg.getAppFn.constName?
          | throwError "unexpected {head} argument in {root}"
        if found.any (· != name) then throwError "ambiguous {head} in {root}"
        found := some name
      todo := f :: a :: todo
    | _ => pure ()
  let some n := found | throwError "missing {head} application in {root}"
  return n

private def mapSource (root : Name) : CoreM Name := do
  let selection ← argument root ``Transported.destroy 6
  argument selection ``Fact.binding 1

private def replaySource (root : Name) : CoreM Name := do
  let read ← argument root ``Fact.matches 1
  let producer ← argument read ``Fact.refresh 2
  unless (← argument root ``Fact.refresh 2) == producer do
    throwError "different capture and application facts in {root}"
  return producer

private def shared (map replay : Name) : CoreM Name := do
  let a ← mapSource map
  let b ← replaySource replay
  unless a == b do throwError "separate facts {a} and {b}"
  return a

private def copies : List (Name × Name) := [
  (``Shared.sourceB,``Copy.sourceB), (``Shared.toAB,``Copy.toAB),
  (``Shared.mappedB,``Copy.mappedB), (``Shared.B.reads,``Copy.reads),
  (``Shared.B.dispatch,``Copy.dispatch)]

private def compare (left right : Name) (renamed := false) : CoreM Unit := do
  let x ← proof left
  let y ← proof right
  unless x.type == y.type do throwError "different statements {left} and {right}"
  if renamed then
    let expected := x.value.replace fun e => do
      let .const n ls := e | none
      return mkConst (← copies.lookup n) ls
    unless expected == y.value do throwError "copy body differs at {right}"
  logInfo m!"equal statements {left} and {right}"

private def owners (env : Environment) : CoreM Unit := do
  let rows := copies.map (fun x => (x.1,`Shared)) ++
    copies.map (fun x => (x.2,`SharedIdentity)) ++
    [(``Shared.B.teardown,`Shared),(``Shared.rejectMap,`Shared),(``Shared.B.rejectMatches,`Shared),
     (``Specialized.rejectMap,`SharedIdentityDirect),(``Specialized.rejectReplay,`SharedIdentityDirect)]
  let wanted : NameSet := rows.foldl (fun s r => s.insert r.1) {}
  let mut seen : NameSet := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if wanted.contains n then
        if seen.contains n then throwError "duplicate proof occurrence {n}"
        seen := seen.insert n
  for (n,owner) in rows do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless seen.contains n && env.header.moduleNames[i.toNat]! == owner do
      throwError "wrong owner of {n}"

set_option maxHeartbeats 14000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  owners env
  for (source,copy) in copies do compare source copy true
  unless (← shared ``Shared.mappedB ``Shared.B.dispatch) == ``Shared.sourceB &&
      (← shared ``Shared.mappedB ``Shared.B.teardown) == ``Shared.sourceB &&
      (← shared ``Copy.mappedB ``Copy.dispatch) == ``Copy.sourceB do
    throwError "wrong selected declaration"
  unless (← argument ``Shared.rejectMap ``Fact.binding 1) == ``Shared.sourceB &&
      (← argument ``Shared.B.rejectMatches ``Fact.refresh 2) == ``Shared.sourceB do
    throwError "changed readers use different facts"
  let old := [``OwnerReset.Replay.deletedBody,``OwnerReset.Replay.parent,`Direct]
  for (mapped,dispatch,src,other) in [
      (``Shared.mappedB,``Shared.B.dispatch,``Shared.sourceB,`SharedIdentity.Copy),
      (``Copy.mappedB,``Copy.dispatch,``Copy.sourceB,`Shared)] do
    checkPass env [mapped] (other :: ``LinkedShift.destroy :: ``Fact.refresh :: old)
      [src,``ShiftTest.mapB,``Transported.destroy,``Fact.binding]
    checkPass env [dispatch] (other :: ``Transported.destroy :: old)
      [src,``ShiftTest.mapB,``Fact.refresh,``Fact.matches,``Reads.capture,
        ``Plan.coverage,``Binding.Holds.destroyStep]
  checkPass env [``Shared.B.exampleNull] (`SharedIdentity.Copy :: ``Transported.destroy :: old)
    [``Shared.sourceB,``Shared.B.teardown,``Plan.Checked.reconstruct,``OwnerReset.Nested.body]
  let control := `Shared :: `Theseus.Framework.Dependencies :: old
  checkPass env [``Specialized.rejectMap]
    (``Specialized.rejectReplay :: ``OwnerReset.Replay.destructor :: control)
    [``Pair.Rejection.leaky,``Transport.Realization]
  checkPass env [``Specialized.rejectReplay] (``Specialized.rejectMap :: control)
    [``Pair.Rejection.leaky,``OwnerReset.Replay.destructor,``Binding.Holds.first]
  checkPass env [``Shared.rejectMap] (`SharedIdentity :: ``Shared.B.rejectMatches :: old)
    [``Pair.Rejection.leaky,``Shared.sourceB,``Fact.binding]
  checkPass env [``Shared.B.rejectMatches] (`SharedIdentity :: ``Shared.rejectMap :: old)
    [``Pair.Rejection.leaky,``Shared.sourceB,``Fact.refresh]
  checkPass env [``Absence.negativeLookup] [``Pair.Rejection.negativeLookup,`Shared]
    [``Absence.initial,``Absence.absent,``Absence.focused,``Absence.attach,``Absence.reject,
      ``Pair.Rejection.beforeJoin,``Fact.matches,``Fact.binding,``Reads.capture]
  for (direct,ref,projected) in [
      (``Specialized.rejectMap,``Direct.rejectMap,``Shared.rejectMap),
      (``Specialized.rejectReplay,``Direct.B.rejectReplay,``Shared.B.rejectMatches)] do
    compare direct ref
    compare direct projected
  compare ``Pair.Rejection.negativeLookup ``Absence.negativeLookup
  logInfo "checked independent uses, both mutation readers and negative lookup"

/-- error: separate facts Shared.sourceB and SharedIdentity.Copy.sourceB -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  discard <| shared ``Shared.mappedB ``Copy.dispatch

/-- error: separate facts SharedIdentity.Copy.sourceB and Shared.sourceB -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  discard <| shared ``Copy.mappedB ``Shared.B.dispatch
end SharedIdentity.Audit
