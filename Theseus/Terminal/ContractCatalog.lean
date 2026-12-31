import Theseus.Terminal.QueryExamples
import Theseus.Terminal.TransformInterview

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
  let row := obj [
    ("name",js kind.name), ("family",js "transform"), ("profile",js "library"),
    ("arguments",toJson ["--transform",kind.name]), ("requiresKey",toJson kind.isKeyed),
    ("interview",js "--infer-transform"), ("domain",js kind.domain),
    ("objective",js kind.description), ("suggestedExamples",toJson kind.suggestedExamples)]
  if kind.isKeyed then row.setObjVal! "keyRole" (js "comparison") else row

def catalog : Thunk Json := Thunk.mk fun _ =>
  let queries := (Query.keyedModes ++ Query.sliceModes).map query
  let transforms := Transform.all.map transform
  let all := queries ++ transforms
  status "suggestions" [
    ("message",js s!"{all.length} named contracts, {queries.length} queries and {transforms.length} transforms"),
    ("count",toJson all.length), ("contracts",toJson all)]

def display (answer : Json) : IO Unit := do
  for flag in ["--infer-keyed","--infer-slice","--infer-transform"] do
    let items := (rows answer "contracts").toList.filter fun item => str item "interview" == flag
    IO.println s!"\n  theseus spec {flag}  ({items.length})"
    for item in items do
      let args := (rows item "arguments").toList.map fun arg => arg.getStr?.toOption.getD ""
      IO.println s!"    {String.intercalate " " args}"
  IO.println "\nUse catalog --json for domains, objectives and example batches."

end Theseus.Terminal.ContractCatalog
