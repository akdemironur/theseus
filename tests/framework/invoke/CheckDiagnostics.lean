import Lean

/-! Reveal the ordered mutation key only after the probe has finished.
Compare sites, counts and causes independently. -/
open Lean

def verdicts (rows : List Json) : Bool := Id.run do
  let expected := [("missing-bound",1),("no-applicable-rule",1),("none",0)]
  if rows.length != expected.length then return false
  for row in rows, (status,n) in expected do
    if (row.getObjValAs? String "site").toOption != some "examples/library/unique_b.cpp:12:15" ||
        (row.getObjValAs? String "cause").toOption != some status ||
        (row.getObjValAs? Nat "residuals").toOption != some n ||
        (row.getObjValAs? Nat "extraneous").toOption != some 0 ||
        (row.getObjValAs? Bool "refutation").toOption != some false then return false
  return true

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected a probe output file"
  let rows := ((← IO.FS.readFile path).splitOn "\n").filterMap fun line =>
    (Json.parse line).toOption.filter fun j =>
      (j.getObjValAs? String "schema").toOption == some "theseus.invoke-diagnostic/1"
  unless verdicts rows do throw <| IO.userError "diagnostic mismatch"
  let first :: tail := rows | throw <| IO.userError "missing probe"
  let controls := [("site",toJson "elsewhere"),("cause",toJson "no-applicable-rule"),
    ("refutation",toJson true),("extraneous",toJson 1)]
  for (field,incorrect) in controls do
    let row := first.setObjVal! field incorrect
    if verdicts (row :: tail) then throw <| IO.userError s!"accepted mutation {field}"
  IO.println "two causes, one source site, repaired, zero extraneous goals, four report controls rejected"
