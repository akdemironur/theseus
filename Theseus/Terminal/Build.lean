import Theseus.Terminal.Core

/-! Compile in a fresh module root. Feedback can reuse identical predecessor
    objects. Acceptance always rebuilds and replays every module from source. -/
namespace Theseus.Terminal
open System Lean

structure Build where
  rt : Runtime
  dir : FilePath
  work : FilePath
  tools : String
  cache : Option FilePath
  timeout : Nat := 240
  done : Json := obj []
  profile : Array Json := #[]
  messages : Json := obj []

def Build.run (b : Build) (cmd : String) (args : Array String) : IO IO.Process.Output := do
  let r ← IO.Process.output {cmd := "timeout", args := #[toString b.timeout,cmd] ++ args, env := b.rt.localEnv b.work, cwd := b.work}
  if r.exitCode == 124 then reject "budget_exhausted" s!"{cmd} exceeded {b.timeout}s"
  return r

private def parseMessages (text : String) : Array Json := Id.run do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    match Json.parse line with
    | .ok row => out := out.push row
    | _ => out := out.push (obj [("severity",js "error"),("data",js line)])
  return out

def objectHash (file : FilePath) : IO String := do
  let digest ← IO.Process.run {cmd := "sha256sum", args := #["--", file.toString]}
  return (digest.take 64).toString

def Build.compile (b : Build) (name : String) (source : Option String := none) :
    IO (Build × Bool) := do
  unless valid name && !["Init","Lean","Std","Theseus"].contains name do
    reject "invalid_input" s!"Unsupported project module {name}"
  let file := name ++ ".lean"
  let output := name ++ ".olean"
  let text ← match source with
    | some text => pure text
    | none => do
      unless ← (b.dir/file).pathExists do reject "missing_input" s!"Missing prerequisite {b.dir/file}"
      IO.FS.readFile (b.dir/file)
  save (b.work/file) text
  let started ← IO.monoMsNow
  let deps ← b.run b.rt.lean.toString #["--deps",file]
  let names := (deps.stdout.splitOn "\n").filterMap fun s => (FilePath.mk s).fileStem
  let inputs := obj ((pairs b.done).filter fun (k,_) => names.contains k)
  let textHash ← sha text
  let key ← sha (toJson [b.tools,name,textHash,inputs.compress,(toJson names).compress]).compress
  let row := obj [("module",js name),("dependencies",toJson names),("inputs",inputs),
    ("fingerprint",js key), ("dependencies_ms",toJson ((← IO.monoMsNow) - started))]
  let mut changes := #[]
  let external := ["include_str", "include_bytes", "IO.FS.", "IO.getEnv"].any (fun marker : String => text.contains marker)
  -- Do not reuse an object whose elaboration reads outside the dependency
  -- graph. Dependent modules receive the actual new object's fingerprint.
  let cache := if deps.exitCode == 0 && source.isNone && !external then b.cache.map (· / name) else none
  let mut reason := if b.cache.isNone then "fresh"
    else if external then "external_input" else if source.isSome then "trial"
    else if deps.exitCode != 0 then "unknown_dependencies" else "cold"
  if let some root := cache then
    if (← (root/"last.json").pathExists) && (← (root/"last.olean").pathExists) then
      let prior ← try read (root/"last.json") catch _ => pure Json.null
      reason := if prior.isNull then "invalid_receipt" else if str prior "tools" != b.tools then "tools"
        else if str prior "source" != textHash then "source" else "dependencies"
      if str prior "key" == key then
        IO.FS.writeBinFile (b.work/output) (← IO.FS.readBinFile (root/"last.olean"))
        -- Another checker may concurrently replace either cache file. Only
        -- use the bytes we verified in this process's private build root.
        if str prior "hash" == (← objectHash (b.work/output)) then
          let profile := b.profile.push (row.mergeObj (obj [("action",js "cached"),
            ("reason",js "unchanged"),("elapsed_ms",toJson 0)]))
          return ({b with profile, done := b.done.setObjVal! name (js key), messages := b.messages.setObjVal! name (field prior "messages")}, true)
        IO.FS.removeFile (b.work/output)
        reason := "invalid_object"
      for (n,v) in pairs inputs do
        if field (field prior "inputs") n != v then changes := changes.push n
  let start ← IO.monoMsNow
  let r ← b.run b.rt.lean.toString #["-j1","-DmaxHeartbeats=25000000","-DmaxRecDepth=8192",
    "-DwarningAsError=true","--json","-R",".","-o",output,file]
  let elapsed := (← IO.monoMsNow) - start
  let msgs := Json.arr (parseMessages (r.stdout ++ "\n" ++ r.stderr))
  let key ← if external && r.exitCode == 0 && (← (b.work/output).pathExists) then
      sha (key ++ (← objectHash (b.work/output)))
    else pure key
  let profile := b.profile.push (row.mergeObj (obj [("action",js "elaborated"),
    ("reason",js reason),("fingerprint",js key),
    ("elapsed_ms",toJson elapsed),("changed_dependencies",toJson changes)]))
  let b := {b with profile, messages := b.messages.setObjVal! name msgs}
  if r.exitCode != 0 || !(← (b.work/output).pathExists) then return (b,false)
  if let some root := cache then
    IO.FS.createDirAll root
    let tmp := root/s!"{← IO.Process.getPID}.olean"
    IO.FS.writeBinFile tmp (← IO.FS.readBinFile (b.work/output))
    IO.FS.rename tmp (root/"last.olean")
    write (root/"last.json") (obj [("key",js key),("hash",js (← objectHash (b.work/output))),
      ("inputs",inputs),("source",js textHash),("tools",js b.tools),("messages",msgs)])
  return ({b with done := b.done.setObjVal! name (js key)},true)

private def quotedNames (names : List String) : IO String := do
  unless names.all (fun n => (n.splitOn ".").all valid) do
    reject "invalid_input" "Expected simple Lean declaration names"
  return "[" ++ String.intercalate "," (names.map ("`" ++ ·)) ++ "]"

private def template := include_str "Audit.lean.in"

/-- Check the result type, origin and assumptions. This is useful for
    feedback on candidates and does not replace independent replay. -/
def Build.compileAudit (b : Build) (modules required : List String) : IO (Build × Bool) := do
  if b.cache.isSome then reject "invalid_input" "Final replay requires a clean build"
  if modules.contains "TerminalAudit" then reject "invalid_input" "TerminalAudit is reserved"
  -- Include helpers even when Proof does not import them. Otherwise an
  -- unused project module could evade the per-declaration assumption check.
  let imports := String.join (modules.map fun name => s!"import {name}\n")
  let audit := imports ++ (template.replace "@MODULES@" (← quotedNames modules)).replace
    "@REQUIRED@" (← quotedNames required)
  b.compile "TerminalAudit" audit

def Build.accept (b : Build) (modules required : List String) : IO Json := do
  let (b,ok) ← b.compileAudit modules required
  let msgs := rows b.messages "TerminalAudit"
  unless ok do reject "rejected" "Typed result or dependency audit failed" [("diagnostics",.arr msgs),("profile",.arr b.profile)]
  let replay := modules ++ ["TerminalAudit"]
  let start ← IO.monoMsNow
  let r ← b.run "leanchecker" replay.toArray
  unless r.exitCode == 0 do reject "rejected" "Independent kernel replay failed" [("log",js (r.stdout ++ r.stderr))]
  return status "verified" [("theorem",js "App.result : App.Claim App.program"),
    ("replayed",toJson replay),("kernel_ms",toJson ((← IO.monoMsNow)-start)),
    ("audit",toJson (msgs.map (str · "data"))),("profile",.arr b.profile)]

private def statementCheck := include_str "Statement.lean.in"

def Build.statement (b : Build) : IO Json := do
  let (b,ok) ← b.compile "Statement" statementCheck
  unless ok do reject "lean_error" "Expected App.Claim (p : Theseus.Program) : Prop" [("diagnostics",field b.messages "Statement")]
  return toJson ((rows b.messages "Statement").map (str · "data"))

/-- Run the same standalone Lean checker a reviewer can run without Theseus.
    Its input is the fresh module directory, never elaborator messages. -/
def Build.trust (b : Build) (args : Array String) : IO Json := do
  if b.cache.isSome then reject "invalid_input" "Trust checks require a clean build"
  let r ← b.run b.rt.lean.toString (#["--run",(b.rt.root/"scripts/Trust.lean").toString] ++ args)
  unless r.exitCode == 0 do
    reject "rejected" "Independent trust check failed" [("log", js (r.stdout ++ r.stderr))]
  let .ok report := Json.parse r.stdout | reject "rejected" "Invalid trust report" [("log",js r.stdout)]
  return report

end Theseus.Terminal
