import Lean

/-! Run one offline job against installed public modules. Each job has
an open worker and, for a partial API, a separate provider worker.
The explicit arm consists of the ordinary Lean declarations exported
by the command. It is checked in its own directory with identical
support, target checks and dependency audit. -/
open Lean System

structure Job where
  id : String
  support : List String
  proof : List String
  audit : String
  deriving FromJson

def directory : FilePath := "tests/framework/invoke"

def failJob (msg : String) : IO α := throw <| IO.userError msg

def parseJob (id : String) : IO Job := do
  let text ← IO.FS.readFile (directory / "jobs.json")
  let .ok jobs := Json.parse text >>= (fromJson? (α := List Job))
    | failJob "invalid invocation manifest"
  let [job] := jobs.filter (·.id == id) | failJob s!"unknown or duplicate job {id}"
  let names := job.support ++ job.proof ++ [job.audit]
  if names.eraseDups != names || names.length > 32 || job.proof.isEmpty ||
      names.any (fun n => n.isEmpty || !n.toList.all Char.isAlphanum) then
    failJob "invalid module inventory"
  return job

def runStage (dir : FilePath) (name exe : String) (args : Array String)
    (exportProof : Bool := false) : IO (List String) := do
  let base := (← IO.getEnv "LEAN_PATH").getD ""
  let path := dir.toString ++ ":" ++ base
  let env := #[("LEAN_NUM_THREADS",some "1"),("LEAN_PATH",some path),
    ("THESEUS_INVOKE_EXPORT",some (if exportProof then "1" else "0"))]
  let start ← IO.monoMsNow
  let res ← IO.Process.output { cmd := exe, args, env }
  let elapsed := (← IO.monoMsNow) - start
  let status := Json.mkObj [("cmd",toJson exe),("args",toJson args),
    ("env",toJson env),("elapsedMs",toJson elapsed),("exit",toJson res.exitCode.toNat)]
  IO.FS.writeFile (dir / (name ++ ".json")) status.pretty
  IO.FS.writeFile (dir / (name ++ ".log")) res.stdout
  IO.FS.writeFile (dir / (name ++ ".stderr")) res.stderr
  IO.println s!"{name} {elapsed} ms, exit {res.exitCode}"
  if res.exitCode != 0 then failJob s!"check {dir}/{name}.log and {name}.stderr"
  if res.stdout.contains "declaration uses `sorry`" then failJob "admission in checked output"
  return (res.stdout ++ res.stderr).splitOn "\n" |>.filter (!·.isEmpty)

def render (src : String) (lines : List String) : IO String := do
  let mut items := #[]
  let mut checked := false
  for line in lines do
    let .ok json := Json.parse line | continue
    if (json.getObjValAs? String "schema").toOption == some "theseus.invoke-source/1" then
      let .ok statement := json.getObjValAs? String "source" | failJob "missing source"
      items := items.push statement
    if (json.getObjValAs? String "schema").toOption == some "theseus.invoke/1" then
      let .ok roots := json.getObjValAs? (List String) "declarations" | failJob "missing exports"
      if roots.length != items.size || checked then failJob "inconsistent export count"
      checked := true
  if !checked || items.isEmpty then failJob "unconfirmed generation"
  let input := src.splitOn "\n"
  let command := fun (line : String) => line.startsWith "cpp_invoke " || line.startsWith "cpp_install "
  let header := input.takeWhile (fun s => !command s)
  let rest := input.drop header.length
  let trailer := rest.dropWhile (fun s => !s.isEmpty)
  if rest.isEmpty || trailer.any command then failJob "expected one invocation"
  return String.intercalate "\n" (header ++ ["open Theseus Theseus.Framework Theseus.Logic",""] ++
    [String.intercalate "\n\n" items.toList] ++ trailer)

def nameOf (rel : String) := rel.replace "/" "."

def checkModule (dir : FilePath) (rel : String) (src : String)
    (exportProof : Bool := false) : IO (List String) := do
  let input := dir / (rel ++ ".lean")
  let output := dir / (rel ++ ".olean")
  IO.FS.writeFile input src
  runStage dir (nameOf rel) "lean"
    #["-j1","-R",dir.toString,"-o",output.toString,input.toString] exportProof

def launch (job : Job) (out : FilePath) : IO Unit := do
  if ← out.pathExists then failJob "choose a new output directory"
  let mut expansions : List (String × String) := []
  for explicit in [false,true] do
    let arm := if explicit then "explicit" else "invoke"
    let dir := out / arm
    IO.FS.createDirAll (dir / directory)
    let modules := ["tests/framework/KernelDeps","tests/framework/AuditModules"] ++
      (["Check"] ++ job.support ++ job.proof ++ [job.audit]).map (fun n : String => (directory / n).toString)
    for rel in modules do
      let worker := job.proof.any (fun n => (directory / n).toString == rel)
      let src ← if explicit && worker then do
          let some generated := expansions.lookup rel | failJob "absent export"
          pure generated
        else IO.FS.readFile (rel ++ ".lean")
      let lines ← checkModule dir rel src (worker && !explicit)
      if worker && !explicit then
        expansions := expansions ++ [(rel,← render src lines)]
    let targets := modules.map nameOf
    let replay ← runStage dir "replay" "leanchecker" (#["-v"] ++ targets.toArray)
    if replay.mergeSort != (targets.map ("replaying " ++ ·)).mergeSort then
      failJob "incomplete replay inventory"
  let summary := Json.mkObj [("schema",toJson "theseus.invoke-checked/1"),
    ("id",toJson job.id),("proof",toJson "checked"),("residuals",toJson 0),
    ("replay",toJson ["invoke/replay.json","explicit/replay.json"])]
  IO.FS.writeFile (out / "checked.json") summary.pretty
  IO.println summary.compress

def main (args : List String) : IO Unit := do
  let [id,root] := args | failJob "usage: lean --run tests/framework/invoke/One.lean ID OUT"
  let path : FilePath := root
  let cwd ← IO.currentDir
  launch (← parseJob id) (if path.isAbsolute then path else cwd / path)
