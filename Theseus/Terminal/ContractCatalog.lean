import Theseus.Terminal.QueryExamples
import Theseus.Terminal.Project

/-! Discover the finite, named selectors without importing a project.
    Each batch uses the same inputs and semantics as its interview.
    Parameterized filters are outside the named catalog. -/
namespace Theseus.Terminal.ContractCatalog
open Lean

private def query (op : Query.Operation) : Json :=
  let inputs := if op.requiresKey then [Query.keyedFirst, Query.keyedSecond]
    else Query.sliceInputs.map fun xs => (xs, (0 : Int))
  let samples := inputs.map fun (xs,k) =>
    let row := obj [("xs",toJson xs), ("expected",toJson (op.answer xs k))]
    if op.requiresKey then row.setObjVal! "key" (toJson k) else row
  op.withKeyRole <| obj [
    ("name",js op.name), ("family",js "query"), ("profile",js "semantic"),
    ("arguments",toJson ["--contract",op.name]), ("requiresKey",toJson op.requiresKey),
    ("interview",js (if op.requiresKey then "--infer-keyed" else "--infer-slice")),
    ("domain",js op.domain), ("objective",js op.objective), ("suggestedExamples",toJson samples)]

private def transform (kind : Transform) : Json :=
  obj (kind.metadata ++ [
    ("name",js kind.name), ("family",js "transform"), ("profile",js "library"),
    ("arguments",toJson ["--transform",kind.name]), ("requiresKey",toJson kind.isKeyed),
    ("interview",js "--infer-transform"), ("domain",js kind.domain),
    ("objective",js kind.description), ("suggestedExamples",toJson kind.suggestedExamples),
    ("boundaryExamples",toJson kind.boundaryExamples), ("effectExample",kind.effectExample.json)])

def catalog : Thunk Json := Thunk.mk fun _ =>
  let queries := (Query.keyedModes ++ Query.sliceModes).map query
  let transforms := Transform.all.map transform
  let all := queries ++ transforms
  status "suggestions" [
    ("message",js s!"{all.length} named contracts, {queries.length} queries and {transforms.length} transforms"),
    ("count",toJson all.length), ("contracts",toJson all)]

/-- Translate a body only after its declaration matches a supported shape.
    The result describes the layout. It cannot select a requirement. -/
private def candidate (entry : Json) (build : String) (decl : Json) (translateBody : IO Func) : IO Json := do
  let skip := fun reason msg => decl.mergeObj (obj
    [("supported",toJson false), ("reason",js reason), ("message",js msg)])
  let readOnly := Query.fitsSignature decl
  let mutableKinds := Transform.all.filter fun k => (k.signatureError? decl).isNone
  if !readOnly && mutableKinds.isEmpty then
    return skip "signature" "No named array contract for this signature."
  try
    let fn ← translateBody
    let (roles,slots,flag,names) ← if readOnly then do
      let (plan,roles) ← Query.discoverLayout fn
      let ops := if plan.arg.isEmpty then Query.sliceModes else Query.keyedModes
      let flag := if plan.arg.isEmpty then "--infer-slice" else "--infer-keyed"
      pure (roles,plan.slots,flag,ops.map (·.name))
    else do
      let (plan,roles) ← Transform.discoverLayout fn
      pure (roles,plan.slots,"--infer-transform",mutableKinds.map (·.name))
    let selection := Project.selectionArguments entry decl build
    let spec := if readOnly then [] else selection
    return decl.mergeObj (obj [("supported",toJson true),
      ("family",js (if readOnly then "query" else "transform")),
      ("profile",js (if readOnly then "semantic" else "library")),
      ("roles",toJson roles), ("slots",toJson slots), ("contracts",toJson names),
      ("interview",js flag), ("argv",toJson (["theseus","spec",flag,"--json"] ++ spec)),
      ("previewArguments",toJson (["--preview",flag] ++ selection))])
  catch e =>
    let err := diagnostic e
    unless ["unsupported","ambiguous","missing_input","invalid_input"].contains (str err "status") do throw e
    return skip "layout" (str err "message")

def forUnit (path : Option String) (unit : String) (index : Option Nat) : IO Json := do
  let entry ← Database.selectEntry path (some unit) index none
  let before ← Database.evidence entry
  let build ← sha before.compress
  let items ← Frontend.Project.mapDefinitions entry (candidate entry build)
  unless (← Database.evidence entry) == before do reject "stale" "Build changed during catalog discovery"
  let count := (items.filter fun item => field item "supported" == toJson true).size
  return status "candidates" [("entry",entry), ("build",js build), ("candidates",.arr items),
    ("count",toJson items.size), ("compatible",toJson count),
    ("message",js s!"{count} of {items.size} definitions have a supported layout. No proof has been checked.")]

def display (answer : Json) : IO Unit := do
  if str answer "status" == "candidates" then
    for item in rows answer "candidates" do
      let label := if field item "supported" == toJson true then
        s!"{str item "interview"}  {(field item "roles").compress}  {(rows item "contracts").size} contracts"
        else str item "message"
      IO.println s!"  {str item "signature"}  {label}"
    IO.println "Use --json for interview commands and preview arguments."
    return
  unless str answer "status" == "suggestions" do return
  for flag in ["--infer-keyed","--infer-slice","--infer-transform"] do
    let items := (rows answer "contracts").toList.filter fun item => str item "interview" == flag
    IO.println s!"\n  theseus spec {flag}  ({items.length})"
    for item in items do
      let args := (rows item "arguments").toList.map fun arg => arg.getStr?.toOption.getD ""
      IO.println s!"    {String.intercalate " " args}"
  IO.println "\nUse catalog --json for domains, objectives and example batches."

end Theseus.Terminal.ContractCatalog
