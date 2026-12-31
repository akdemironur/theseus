import Theseus.Terminal.QueryExamples

/-! Compare generated statements as data. Do not compile either file,
    consult an implementation or accept arbitrary Lean fragments. -/
namespace Theseus.Terminal.Query
open Lean System

private def answer (op : Operation) (xs : List Int) (key : Int) : Option Nat :=
  match op with
  | .named kind => predict xs key kind
  | .countWhere clauses => some (CountWhere.count clauses xs key)

private def readDraft (path : FilePath) : IO Reviewed := do
  unless ← path.pathExists do reject "missing_input" s!"Missing {path}"
  let some query := reviewed? (← IO.FS.readFile path)
    | reject "unsupported" s!"Expected a complete generated query spec in {path}"
  for (row, i) in query.samples.zipIdx do
    let value := answer query.op row.xs row.key
    unless value == row.expected do
      reject "inconsistent" s!"Example {i} disagrees with the contract in {path}"
        [("index",toJson i), ("expected",toJson row.expected), ("predicted",toJson value)]
  return query

private def describe (query : Reviewed) : Json :=
  let examples := query.samples.map fun row =>
    obj [("xs",toJson row.xs), ("key",toJson row.key), ("expected",toJson row.expected)]
  obj [("name",js query.op.name), ("domain",js query.op.domain),
    ("objective",js query.op.objective), ("roles",toJson query.roles),
    ("slots",toJson query.slots), ("examples",toJson examples)]

private def clauses : Operation → List CountWhere.Clause
  | .named _ => []
  | .countWhere cs => cs

private def observation (before after : Operation) (xs : List Int) (key : Int) : Json :=
  obj [("xs",toJson xs), ("key",toJson key),
    ("before",toJson (answer before xs key)), ("after",toJson (answer after xs key))]

/-- Sortedness is the only optional input condition in this grammar.
    Return probes stay in the common domain. No result here proves
    equivalence or says anything about a selected C++ implementation. -/
def diffQuery (beforeFile afterFile : FilePath) : IO Json := do
  let before ← readDraft beforeFile
  let after ← readDraft afterFile
  let a := describe before
  let b := describe after
  let fields := ["domain","objective","roles","slots","examples"]
  let changes := fields.filter fun k => field a k != field b k ||
    (k == "objective" && before.op.name != after.op.name)
  let domain := if before.op.domain == after.op.domain then "same"
    else if (answer after.op [1,0] 0).isNone then "narrower" else "wider"
  let domainWitness := if domain == "same" then Json.null else observation before.op after.op [1,0] 0
  let probes := CountWhere.probes (clauses before.op ++ clauses after.op)
  let mismatch := probes.find? fun (x,k) => answer before.op [x] k != answer after.op [x] k
  let returnWitness := match mismatch with
    | some (x,k) => observation before.op after.op [x] k
    | none => Json.null
  let conflicts := before.samples.zipIdx.filterMap fun (row,i) =>
    if answer after.op row.xs row.key == row.expected then none
    else some ((observation before.op after.op row.xs row.key).setObjVal! "index" (toJson i))
  let delta := (after.slots : Int) - (before.slots : Int)
  let message := if changes.isEmpty then "Identical generated specifications."
    else s!"Review changes to {String.intercalate ", " changes}. No proof was checked."
  return status (if changes.isEmpty then "query_unchanged" else "query_changed")
    [("scope",js "spec-only"), ("changes",toJson changes), ("domain",js domain),
     ("before",a), ("after",b), ("domainWitness",domainWitness), ("returnWitness",returnWitness),
     ("slotDelta",toJson delta), ("exampleConflicts",toJson conflicts), ("message",js message)]

end Theseus.Terminal.Query
