import ReceiptAudit
import Rejection
import MaintenanceLink

/-! Read the two closed traces, including losing rules, registration order,
    negative lookups and declaration provenance. Accepted parent judgments
    remain the independent kernels' targets. This diagnostic has no role
    in constructing their proofs. -/
namespace Maintenance
open Lean Theseus Theseus.Framework Theseus.Framework.Revalidate

private def node : Occurrence.Node → String
  | .stmt s => reprStr s
  | .expr e => reprStr e

def describe (p : Program) (cfg : Revalidate.Policy) : Plan → Json
  | .site key i path =>
    let current := focus p key i path
    Json.mkObj [("site",toJson key),("index",toJson i),("path",toJson path),
      ("matches",toJson (p.funcs.filter (·.name == key)).length),
      ("parameters",toJson (current.map fun f => reprStr f.params)),
      ("signature",toJson (current.map fun f => reprStr f.signature)),
      ("body",toJson (current.map fun f => node f.node))]
  | .call key =>
    let r := Binding.read p key
    Json.mkObj [("lookup",toJson r.key),("matches",toJson (r.functions.map reprStr)),
      ("constant",toJson r.constant)]
  | .layout owner =>
    Json.mkObj [("layout",toJson owner),
      ("rows",toJson ((p.records.filter (·.name == owner)).map reprStr))]
  | .search task =>
    Json.mkObj [("search",toJson (reprStr task)),
      ("winner",toJson ((cfg.choose task).map fun c => c.law.toString))]
  | .both l r => Json.arr #[describe p cfg l,describe p cfg r]

def bundle (p : Program) (plan : Plan) (cfg : Revalidate.Policy) (other : String)
    (parent : Nat) (changed : List Nat) : Json :=
  Json.mkObj [("retained",describe p cfg plan),("policy",toJson (reprStr cfg)),
    ("order",toJson (cfg.rules.map fun r => r.law.toString)),
    ("negative",describe p cfg (.call other)),
    ("observer",describe p cfg (.site ((p.funcs[2]?.map (·.name)).getD "") 2 [0,0,0])),
    ("changed",describe p cfg (.site ((p.funcs[parent]?.map (·.name)).getD "") parent changed)),
    ("definitions",toJson (p.funcs.map fun f =>
      Json.mkObj [("key",toJson f.name),("body",toJson (reprStr f.body)),
        ("parameters",toJson (reprStr f.params)),("result",toJson (reprStr f.result)),
        ("nonThrowing",toJson f.nonThrowing)]))]

private def traceA (p : Program) : Json :=
  bundle p Count.Replay.plan Count.Replay.policy Pair.Edits.dropB.key 9 [1,1,0,1,0,0]

private def traceB (p : Program) : Json :=
  bundle p OwnerReset.Replay.plan OwnerReset.Replay.cfg Pair.Edits.oldCount.key 4 [0,1,0]

#eval IO.println (Json.mkObj [("A",traceA Pair.a),("EditA",traceA Pair.editA),
    ("B",traceB Pair.b),("EditB",traceB Pair.editB)]).compress

end Maintenance
namespace Maintenance
open Lean

private def project (mod : Name) : Bool :=
  ![`Init,`Std,`Lean,`Lake,`Batteries,`Qq,`Iris].any (·.isPrefixOf mod)

/-- Keep direct edges through all project declarations, traversing their
    opaque values as well as their types. Library units outside the project
    are bound by the resolved import inventory and toolchain. -/
private def dependencies (env : Environment) (roots : List Name) : CoreM Unit := do
  let mut visit := roots
  let mut seen : NameSet := {}
  let mut values := #[]
  while let decl :: tail := visit do
    visit := tail
    if seen.contains decl then continue
    seen := seen.insert decl
    let some idx := env.getModuleIdxFor? decl | throwError "unknown origin {decl}"
    let mod := env.header.moduleNames[idx.toNat]!
    unless project mod do continue
    let some info := env.checked.get.find? decl | throwError "missing dependency {decl}"
    let mut uses := info.type.getUsedConstants.toList
    if let some v := info.value? (allowOpaque := true) then
      uses := v.getUsedConstants.toList ++ uses
    if let .inductInfo ind := info then uses := ind.ctors ++ uses
    visit := uses ++ visit
    values := values.push (Json.arr #[toJson decl.toString, toJson mod.toString,
      toJson ((uses.map Name.toString).toArray.qsort (· < ·))])
  let mut types := #[]
  for root in roots do
    let info ← getConstInfo root
    let signature ← Meta.MetaM.run' do return (← Meta.ppExpr info.type).pretty
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unapproved axiom {ax}"
    types := types.push (Json.mkObj [("name",toJson root.toString),("type",toJson signature),
      ("axioms",toJson (axioms.map Name.toString))])
  let mut modules := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    modules := modules.push (Json.arr #[toJson name.toString,
      toJson (data.imports.map (·.module.toString))])
  logInfo (Json.mkObj [("modules",Json.arr modules),("terms",Json.arr values),
    ("roots",Json.arr types)]).compress

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  Theseus.Tests.checkPass env [``Maintenance.twice]
    [`Pair,`Observers,`Accumulator,`OwnerDestroy,`ReceiptCases]
    [``Theseus.Logic.Indexed.Rule,``Theseus.Logic.Indexed.Changes]
  Theseus.Tests.checkPass env [``Maintenance.linksA,``Maintenance.linksB]
    [``Count.Replay.exchanged,``OwnerReset.Replay.exchanged]
    [``Maintenance.twice,``Maintenance.originalA,``Maintenance.originalB,
      ``Observers.retainedA,``Observers.retainedB]
  dependencies env [``Count.Replay.exchanged,``Observers.retainedA,
    ``OwnerReset.Replay.exchanged,``Observers.retainedB,
    ``Pair.Edits.bindings,``Pair.Edits.retained,``Pair.Edits.exactA,``Pair.Edits.exactB,
    ``Pair.Edits.changed,``Pair.Rejection.policyChanges,``Pair.Rejection.negativeLookup,
    ``Pair.Rejection.destructorChange,``Pair.Rejection.substitutions,
    ``Pair.Rejection.contextChanges,``Pair.Rejection.siblings,
    ``Pair.Edits.decision,``Pair.Edits.nullArm,``Observers.siteA,``Observers.siteB,
    ``Maintenance.rejectA,``Maintenance.rejectB,``Maintenance.twice,
    ``Maintenance.linksA,``Maintenance.linksB]

end Maintenance
