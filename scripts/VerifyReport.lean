import Lean.Data.Json

/-! Read Lean's JSON diagnostics. Only a final unsolved-goals error
    contributes a row. An optional cpp_report at the same endpoint can
    add source metadata. Earlier snapshots cannot reopen solved goals. -/
open Lean

private def field (m : Json) (k : String) :=
  (m.getObjVal? k).toOption.getD Json.null

private def value (m : Json) (k : String) :=
  ((field m k).getStr?).toOption.getD ""

def main (args : List String) : IO UInt32 := do
  let [stage,path] := args | return 1
  let mut messages := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let .ok msg := Json.parse line | IO.eprintln line; return 1
    messages := messages.push msg
  let mut openGoals := false
  let mut failed := false
  for msg in messages do
    if value msg "severity" != "error" then continue
    if value msg "kind" != "Tactic.unsolvedGoals" then
      IO.eprintln s!"{stage}: {value msg "data"}"
      failed := true
      continue
    openGoals := true
    let mut report := Json.null
    for item in messages do
      if value item "severity" != "information" ||
          field item "endPos" != field msg "endPos" then continue
      if let .ok row := Json.parse (value item "data") then
        if field row "schema" == toJson 1 && (field row "obligations").getArr?.isOk then
          report := row
    IO.println (Json.mkObj [("module",toJson stage),("pos",field msg "pos"),
      ("goals",field msg "data"),("report",report)]).compress
  if failed then return 1
  if openGoals then return 2
  IO.eprintln s!"{stage} failed without a Lean goal diagnostic"
  return 1
