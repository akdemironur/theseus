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

def parseJob (id text : String) : IO Job := do
  -- The launcher checks the complete manifest before decoding it.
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
  unless res.stderr.isEmpty do failJob s!"unexpected diagnostics in {name}.stderr"
  return res.stdout.splitOn "\n" |>.filter (!·.isEmpty)

/-- The untampered job list determines the module paths. Check the bytes
    we actually read, using the same offline utility as the importer. -/
def pinnedText (path : FilePath) (digest : String) : IO String := do
  let bytes ← IO.FS.readBinFile path
  let r ← IO.Process.binOutput { cmd := "sha256sum" } (some bytes)
  let some out := String.fromUTF8? r.stdout | failJob "invalid digest output"
  unless r.exitCode == 0 && (out.take 64).toString == digest do
    failJob s!"changed invocation input {path}"
  let some text := String.fromUTF8? bytes | failJob s!"invalid UTF-8 in {path}"
  return text

/-- Only this launcher sees the profile. The solver sees the original
    commands. The independent audit modules check the actual Lean types. -/
structure Profile where
  id : String
  stem : String
  fuel : Nat
  consumer : Bool
  providers : List String
  auditPin : String

def profiles : List Profile := [
  ⟨"award", "Award", 180, false, [],
    "11e42fd87f16c41c6cdca8ebd21471aa8fe6227f9822847ac505d744c8e99083"⟩,
  ⟨"erase", "Erase", 400, false, [],
    "ea9ecc8683bf1a8fd1181d9796094a6de4165a611fe86739bf46bcbbb3c520e8"⟩,
  ⟨"queue", "Queue", 1200, false,
    ["construct","pop","size","destroy"].map ("Theseus.Applications.Bounded." ++ ·),
    "efe15b5c6246e460ceab4a54d9a73334a7044d2571305885cfa923b2156a9671"⟩,
  ⟨"unique", "Unique", 1200, false,
    ["empty","adopt","move","observe","replaceWith","assign","selfAssign","destroy"].map
      ("Theseus.Applications.Owner." ++ ·),
    "4bc258aec2c4fb5d9cf555e0ce4853d9400ec84544a0879b739b8701e8a790bf"⟩,
  ⟨"combined", "CombinedAB", 512, true,
    ["Combined.Install.specAB","Combined.Install.lifeAB","@Combined.Install.stableAB",
     "Eq.refl Combined.Install.lifeAB.installed.blocks[0]?",
     "Eq.refl Combined.Install.lifeAB.installed.constantFloor",
     "Owner.Native.combinedAB.ops","Combined.Install.active Owner.Native.abIds.field",
     "Combined.Install.destroyAB","Combined.Install.declareAB"],
    "93d237bf067535b444ee2ecccf83c6821963c485013a96bfdc4437ac299850ab"⟩]

def Profile.roles (p : Profile) (installer : Bool) : List String :=
  let finish := ["verified","safe","outcome"]
  if installer then "installed" :: finish
  else if p.consumer then ["caller","selected","lookup","linked","witness"]
  else ["caller","selected","body","linked","lookup","witness"] ++
    (if p.providers.isEmpty then finish else [])

def Profile.rootName (p : Profile) (part : String) : String :=
  "InvokeCases." ++ p.stem ++ "." ++ part

def Profile.checkAudit (p : Profile) (lines : List String) : IO Unit := do
  let roles := p.roles false ++ (if p.providers.isEmpty then [] else p.roles true)
  let reports := (roles.filter (· != "selected")).map (fun n => "matched " ++ p.rootName n)
  unless lines.mergeSort == reports.mergeSort do failJob s!"wrong endpoint checks for {p.id}"

def Profile.providerReport (p : Profile) (installer : Bool) : List String :=
  if installer then [(toJson p.providers).compress] else []

def Profile.explicitReport (p : Profile) (installer : Bool) (lines : List String) : IO Unit := do
  unless lines == p.providerReport installer do failJob s!"unexpected explicit report for {p.id}"

/-- Each declaration must precede the single closing report for that worker.
    A staged client opens an installation obligation. Only its named
    installer can close it and report the selected providers. -/
def Profile.exports (p : Profile) (installer : Bool) (lines : List String) : IO (List String) := do
  if installer && p.providers.isEmpty then failJob "unexpected installer"
  let roles := p.roles installer
  let install := if installer || p.providers.isEmpty then "closed" else "required"
  let fields := [("schema",toJson "theseus.invoke/1"), ("root",toJson ("InvokeCases." ++ p.stem))]
  let extra := if installer || p.consumer then [] else
    [("fuel",toJson p.fuel), ("proof",toJson "checked"), ("replay",toJson "leanchecker -v")]
  let last := [("install",toJson install), ("declarations",toJson (roles.map p.rootName))]
  let expected := [(Json.mkObj (fields ++ extra ++ last)).compress] ++ p.providerReport installer
  let tail := lines.drop roles.length
  unless tail == expected do failJob s!"wrong export report for {p.id}"
  let mut items := #[]
  for name in roles, line in lines.take roles.length do
    let .ok row := Json.parse line | failJob "expected declaration record"
    let .ok source := row.getObjValAs? String "source" | failJob "missing source"
    let record := Json.mkObj [("schema",toJson "theseus.invoke-source/1"),("source",toJson source)]
    let kind := if name == "selected" then "def " else "theorem "
    unless line == record.compress && source.startsWith (kind ++ p.stem ++ "." ++ name ++ " ") do
      failJob s!"wrong exported declaration {p.rootName name}"
    if name == "witness" && !source.endsWith s!" :=\n  Library.Execution.witness {p.fuel} (by decide +kernel)" then
      failJob "wrong execution budget"
    items := items.push source
  return items.toList

def Profile.render (p : Profile) (installer : Bool) (src : String) (items : List String) : IO String := do
  let input := src.splitOn "\n"
  let command := fun (line : String) => line.startsWith "cpp_invoke " || line.startsWith "cpp_install "
  let header := input.takeWhile (fun s => !command s)
  let rest := input.drop header.length
  let trailer := rest.dropWhile (fun s => !s.isEmpty)
  let [line] := input.filter command | failJob "expected one invocation"
  let action := if installer then "cpp_install " else "cpp_invoke "
  unless line.startsWith (action ++ p.stem ++ " ") do failJob "wrong invocation role"
  return String.intercalate "\n" (header ++ ["open Theseus Theseus.Framework Theseus.Logic",""] ++
    [String.intercalate "\n\n" items] ++ trailer)

def nameOf (rel : String) := rel.replace "/" "."

def checkModule (dir : FilePath) (rel : String) (src : String)
    (exportProof : Bool := false) : IO (List String) := do
  let input := dir / (rel ++ ".lean")
  let output := dir / (rel ++ ".olean")
  IO.FS.writeFile input src
  runStage dir (nameOf rel) "lean"
    #["-j1","-R",dir.toString,"-o",output.toString,input.toString] exportProof

/-- Bind the independently typed checks to reviewed source bytes. Load
    each local module once for the two separate elaborations. -/
def inputs (job : Job) (p : Profile) (modules : List String) : IO (List (String × String)) := do
  let audit := (directory / job.audit).toString
  let locked := [
    ("tests/framework/KernelDeps","2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5"),
    ("tests/framework/AuditModules","2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95"),
    ("tests/framework/invoke/Check","4622f7435258d33d016fbebfec9b18bbe9f444476be51f0ed50f557d296552d3"),
    (audit,p.auditPin)]
  modules.mapM fun rel => do
    let file := FilePath.mk (rel ++ ".lean")
    let src ← match locked.lookup rel with
      | some digest => pinnedText file digest
      | none => IO.FS.readFile file
    return (rel,src)

def launch (id : String) (out : FilePath) : IO Unit := do
  if ← out.pathExists then failJob "choose a new output directory"
  let [p] := profiles.filter (·.id == id) | failJob s!"unknown or duplicate profile {id}"
  let text ← pinnedText (directory / "jobs.json")
    "4acd66a222f3bf9b77d2a2fbd4e0547ef19ab23afa339e335c84035e6751880e"
  let job ← parseJob id text
  let _ ← pinnedText (directory / "expected.json")
    "acbce9e183c268c3d351a83d626472fb7f5bdeef0537024bad9b9772c664c526"
  let first :: _ := job.proof | failJob "no open worker"
  let stages := if p.providers.isEmpty then [first] else [first,"Install" ++ first]
  unless job.proof == stages && job.audit == "Audit" ++ first do
    failJob "wrong installation or audit"
  let modules := ["tests/framework/KernelDeps","tests/framework/AuditModules"] ++
    (["Check"] ++ job.support ++ job.proof ++ [job.audit]).map (fun n : String => (directory / n).toString)
  let sources ← inputs job p modules
  let mut expansions : List (String × String) := []
  for explicit in [false,true] do
    let arm := if explicit then "explicit" else "invoke"
    let dir := out / arm
    IO.FS.createDirAll (dir / directory)
    for (rel,original) in sources do
      let worker := job.proof.any (fun n => (directory / n).toString == rel)
      let src ← if explicit && worker then do
          let some generated := expansions.lookup rel | failJob "absent export"
          pure generated
        else pure original
      let lines ← checkModule dir rel src (worker && !explicit)
      if worker then
        let installer := rel != (directory / first).toString
        if explicit then p.explicitReport installer lines
        else
          let items ← p.exports installer lines
          expansions := expansions ++ [(rel,← p.render installer src items)]
      else if rel == (directory / job.audit).toString then p.checkAudit lines
      else unless lines.isEmpty do failJob s!"unexpected output from {rel}"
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
  launch id (if path.isAbsolute then path else cwd / path)
