import MixOwnerEager
import MixOwnerReplay
import MixOwnerStructural
import MixOwnerNormalized
import MixOwnerNamed
import MixOwnerJoined
import MixOwnerStructuralNormalized
import MixOwnerNormalizedJoin
import MixOwnerAll
import MixOwnerControls
import tests.framework.AuditParts

/-! All roots have the original open caller type. Separate the proof
    dependencies of each arm from the modules visible to its elaborator. -/
namespace MixOwner.Audit
open Lean Theseus Tests Framework Framework.Automatic

structure Arm where
  file : Name
  root : Name
  gate : Name
  split : Name

private def arms : List Arm := [
  ⟨`MixOwnerEager,``eager,``Automatic.Expression.gate,``direct⟩,
  ⟨`MixOwnerReplay,``MixOwner.replay,``Automatic.Expression.gate,``direct⟩,
  ⟨`MixOwnerStructural,``structural,``Automatic.Expression.gate,``checked⟩,
  ⟨`MixOwnerNormalized,``normalized,``Automatic.Expression.gate,``direct⟩,
  ⟨`MixOwnerNamed,``named,``GateJoin.namedGate,``direct⟩,
  ⟨`MixOwnerJoined,``joined,``GateJoin.gate,``direct⟩,
  ⟨`MixOwnerStructuralNormalized,``structuralNormalized,``Automatic.Expression.gate,``checked⟩,
  ⟨`MixOwnerNormalizedJoin,``normalizedJoin,``GateJoin.gate,``direct⟩,
  ⟨`MixOwnerAll,``combined,``GateJoin.gate,``checked⟩]

private def uses (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => uses key f + uses key a
  | .lam _ t b _ | .forallE _ t b _ => uses key t + uses key b
  | .letE _ t v b _ => uses key t + uses key v + uses key b
  | .mdata _ t | .proj _ _ t => uses key t
  | _ => 0

private def importsFor (env : Environment) (arm : Arm) : CoreM Unit := do
  let mut parents : Std.HashMap Name (List Name) := {}
  for n in env.header.moduleNames, d in env.header.moduleData do
    parents := parents.insert n (d.imports.toList.map (·.module))
  let mut seen : NameSet := {}
  let some direct := parents[arm.file]? | throwError "missing {arm.file}"
  let mut todo := direct
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ps := parents[n]? | throwError "unresolved {n}"
    todo := ps ++ todo
  let modules := seen.toList
  for mod in modules do
    if arms.any (·.file == mod) ||
        [`Theseus.Applications.Owner,`GuardMove,`JoinOwnerLink,`JoinOwnerWitness].contains mod then
      throwError "{arm.root} imported {mod}"
  let localNames := modules.filter fun n =>
    ![`Init,`Lean,`Std,`Batteries,`Lake,`Qq,`Iris,`Theseus].any (·.isPrefixOf n)
  let info := Json.mkObj [("arm",toJson arm.root.toString),("closure",toJson modules.length),
    ("project",toJson (modules.filter (`Theseus).isPrefixOf).length),
    ("support",toJson (localNames.map Name.toString))]
  logInfo m!"owner-imports {info.compress}"

private def forbidden : List Name :=
  [``Applications.Owning.get,`Theseus.Applications.Owner,`Theseus.Library.Unique.Client,
   `Campaign.client,`GuardMove,``GateJoin.client,``GateJoin.direct,``GateJoin.named,
   ``GateJoin.normalized,`GateJoin.verified,`GateJoin.witness,`Theseus.initial_sound,
   `Theseus.Framework.Normalize.prepare,`Theseus.Framework.Normalize.validate]

private def audit (env : Environment) (a : Arm) : CoreM Unit := do
  let .thmInfo decl ← getConstInfo a.root | throwError "expected proof {a.root}"
  unless decl.type.equal (← getConstInfo ``GateJoin.direct).type do
    throwError "changed caller target {a.root}"
  let some idx := env.getModuleIdxFor? a.root | throwError "unresolved {a.root}"
  unless env.header.moduleNames[idx.toNat]! == a.file do throwError "wrong module {a.root}"
  for (key,n) in [(``MixOwner.call,3),(a.split,3),(a.gate,2),(``Right.short,1),(``Right.more,1)] do
    let count := uses key decl.value
    unless count == n do throwError "{a.root} uses {key} {count} times, expected {n}"
  let packet := [``GateJoin.gate,``GateJoin.tail,``GateJoin.observe,``Join.Edge.inject,``Join.fork,``Join.bind]
  let named := [``GateJoin.namedGate,``GateJoin.namedTail]
  let plain := [``Automatic.Expression.gate]
  let choices := if a.gate == ``GateJoin.gate then packet
    else if a.gate == ``GateJoin.namedGate then named else plain
  let rejected := (packet ++ named ++ plain).filter (!choices.contains ·)
  let structureLaws := [``checked,``links,``Separation.atTarget,``Separation.replay,``Separation.sound]
  let (split,other) := if a.split == ``direct then ([``direct],structureLaws) else (structureLaws,[``direct])
  checkPass env [a.root] (forbidden ++ rejected ++ other ++ (arms.map (·.root)).erase a.root)
    (choices ++ split ++ [``MixOwner.call,``Take.rule,``Library.Unique.Spec,``Campaign.program,
     ``Applications.Owning.move,``Applications.Owning.cleanup,``Run.inner,``Run.branch])
  importsFor env a

set_option maxHeartbeats 18000000 in
run_meta do
  let env ← getEnv
  for arm in arms do audit env arm
  checkPass env [``MixOwner.call,``direct,``Demand] forbidden [``Take.rule]
  checkParts env ((arms.map (·.file)) ++ [`MixOwnerControls,`MixOwnerCertificate]) forbidden
    [``rejectPointee,``rejectLostOrder,``recover,``Separation.atTarget]

end MixOwner.Audit
