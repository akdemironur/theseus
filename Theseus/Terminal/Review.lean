import Theseus.Terminal.Tasks

/-! Review an ordinary semantic statement independently of any proof.
The checker sees only the archived import, spec and reviewed lock. -/
namespace Theseus.Terminal
open Lean System

def Runtime.semanticTools (rt : Runtime) : IO String := do
  sha (toJson (← (← rt.checkers).mapM objectHash)).compress

namespace Review

private def sources (dir : FilePath) : IO (Json × Json × String × String × Option Json) := do
  for name in ["contract.lock.json","Imported.lean","Spec.lean","source.json"] do
    unless ← (dir/name).pathExists do reject "missing_input" s!"Missing reviewed file {dir/name}"
  let tasks ← Tasks.declared dir
  return (← read (dir/"contract.lock.json"), ← read (dir/"source.json"),
    ← IO.FS.readFile (dir/"Imported.lean"), ← IO.FS.readFile (dir/"Spec.lean"), tasks)

def checkedInputs (rt : Runtime) (dir : FilePath) (digest : String) :
    IO (Json × Json × String × String × Option Json) := do
  let inputs ← sources dir
  let (lock, source, code, spec, tasks) := inputs
  unless (← sha lock.compress) == digest do reject "stale" "Reviewed lock digest does not match"
  unless str (field lock "boundary") "profile" == "semantic" do
    reject "unsupported" "Expected a semantic statement"
  unless str lock "tools" == (← rt.semanticTools) do
    reject "stale" "Use the same verification tools as the reviewed contract"
  let selection := field lock "selection"
  let translation := str lock "translation"
  let receipt ← sha (without source ["translation"]).compress
  unless spec == str lock "spec" && (← sha code) == translation &&
      str source "translation" == translation && code.startsWith ("-- Theseus source " ++ receipt ++ "\n") &&
      field lock "tasks" == tasks.getD Json.null && field lock "build" == field source "build" &&
      ["signature","key","result","file"].all (fun k => field selection k == field source k) do
    reject "stale" "Spec, import, tasks or receipt differ from the lock"
  -- A changed manifest is stale. A matching but invalid archived graph
  -- is an input error, even if no answer files have been submitted yet.
  Tasks.validate tasks
  return inputs

def review (rt : Runtime) (path : FilePath) (digest : String) (timeout : Nat) : IO Json := do
  let inputs ← checkedInputs rt path digest
  let (lock, source, code, spec, tasks) := inputs
  IO.FS.withTempDir fun dir => do
    save (dir/"Imported.lean") code
    save (dir/"Spec.lean") spec
    write (dir/"contract.lock.json") lock
    let b : Build := {rt, dir, work := dir, tools := "", cache := none, timeout}
    let report ← b.trust #["--review",dir.toString,digest]
    unless str report "review" == "statement-only" && field report "statement" == field lock "boundary" &&
        str report "lock" == digest && field report "translation" == field lock "translation" do
      reject "rejected" "Independent replay did not confirm the archived statement"
    let current ← try pure ((← sources path) == inputs) catch _ => pure false
    unless current && str lock "tools" == (← rt.semanticTools) do
      reject "stale" "Reviewed inputs or tools changed during replay"
    return status "reviewed" [("review",js "statement-only"), ("lock",js digest),
      ("selection",field lock "selection"), ("signature",field source "signature"),
      ("translation",field lock "translation"), ("spec",js spec), ("tasks",tasks.getD Json.null),
      ("statement",field lock "statement"), ("boundary",field lock "boundary"),
      ("message",js "Statement and translation checked. No proof was loaded.")]

-- Pin the optional human-readable C++ preview to the proposed contract.
-- This detects changed bytes. The statement itself refers to the AST.
private def candidateMarker := "-- Candidate preview SHA-256 "

def checkPreview (dir : FilePath) : IO Unit := do
  let cpp := dir/"candidate.cpp"
  let spec ← IO.FS.readFile (dir/"Spec.lean")
  let marks := (spec.splitOn "\n").filter (·.startsWith candidateMarker)
  if ← cpp.pathExists then
    unless marks == [candidateMarker ++ (← objectHash cpp)] do
      reject "stale" "The C++ preview differs from the generated contract"
  else if !marks.isEmpty then reject "stale" "Missing candidate.cpp"

end Review
end Theseus.Terminal
