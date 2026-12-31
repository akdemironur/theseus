import Theseus.Frontend.Project
import Theseus.Terminal.Draft
import Theseus.Terminal.TransformInterview
import Theseus.Terminal.Review
import Theseus.Terminal.Tasks

namespace Theseus.Terminal
open Lean System

def schema := "theseus.project/v1"
def configFile : FilePath := ".theseus/project.json"

private def checkTarget (name : String) : IO Unit := do
  unless valid (name.replace "-" "_") do reject "invalid_input" "Use a simple --target name"

private def validEntry (j : Json) : Bool :=
  (field j "entry").getNat?.isOk && !(str j "database").isEmpty &&
    (str j "identity").length == 64 && (str j "identity").toList.all Char.isHexDigit

/-- A missing map is a v1 project with only the shared build selection.
    An explicitly malformed map must never silently redirect a target. -/
private def targetEntries (cfg : Json) : IO Json := do
  let .ok entries := cfg.getObjVal? "targetEntries" | return obj []
  unless entries.getObj?.isOk do
    reject "invalid_input" "Expected an object for targetEntries in .theseus/project.json"
  return entries

private def currentConfig : IO (Option Json) := do
  if ← configFile.pathExists then return some (← read configFile)
  return none

/-- The JSON file is replaced by rename, so lock a stable sibling instead.
    Keep Clang and Lean work outside the critical section. -/
private def withConfigLock (action : IO α) : IO α := do
  IO.FS.createDirAll ".theseus"
  IO.FS.withFile ".theseus/project.write.lock" .append fun h => do
    h.lock
    try action finally h.unlock

private def configure (before : Option Json) (e : Json) (target : Option String) : IO Json := do
  let cfg := before.getD (obj [("schema",js schema),("targets",obj [])])
  unless str cfg "schema" == schema && (field cfg "targets").getObj?.isOk do
    reject "invalid_input" "Incompatible project schema"
  let pins ← targetEntries cfg
  let binding := obj [("database",field e "database"),("entry",field e "index"),("identity",field e "id")]
  let cfg := if before.isSome && target.isSome then cfg else cfg.mergeObj binding
  if let some name := target then
    unless validEntry cfg do reject "invalid_input" "Run theseus init to restore the default build entry"
    let cfg := cfg.setObjVal! "targetEntries" (pins.setObjVal! name binding)
    return cfg.setObjVal! "active" (js name)
  return cfg

def init (path unit : Option String) (index : Option Nat) (target : Option String := none) : IO Json := do
  if let some name := target then checkTarget name
  let e ← Database.selectEntry path unit index none
  let cfg ← withConfigLock do
    let cfg ← configure (← currentConfig) e target
    write configFile cfg
    return cfg
  if let some name := target then
    return status "initialized" [("entry",e),("target",js name),("next",js s!"theseus inspect --target {name}")]
  let pins ← targetEntries cfg
  let active := str cfg "active"
  if (pins.getObjVal? active).isOk then
    let names := (List.range ((pairs pins).length + 1)).map fun i => s!"shared{i}"
    let name := (names.find? (fun n => !(pins.getObjVal? n).isOk)).getD "default"
    return status "initialized" [("entry",e),("next",js s!"theseus inspect --target {name}"),
      ("message",js s!"Changed the shared default. Active target {active} retains its own build entry.")]
  return status "initialized" [("entry",e),("next",js "theseus inspect")]

structure Project where
  rt : Runtime
  cfg : Json
  target : String
  dir : FilePath
  entry : Json
  decl : Json := obj []
  code : String := ""
  configPath : FilePath := configFile
  explicitTarget : Bool := false

def load (rt : Runtime) (target : Option String) : IO Project := do
  unless ← configFile.pathExists do reject "missing_input" "Run theseus init from the application root"
  let cfg ← read configFile
  unless str cfg "schema" == schema do reject "invalid_input" "Incompatible project schema"
  unless (field cfg "targets").getObj?.isOk && validEntry cfg &&
      (!(cfg.getObjVal? "active").isOk || !(str cfg "active").isEmpty) do
    reject "invalid_input" "Invalid .theseus/project.json. Check the recorded selection and run init again."
  let name := target.getD ((field cfg "active").getStr?.toOption.getD "default")
  checkTarget name
  let pin := (← targetEntries cfg).getObjVal? name
  let binding := pin.toOption.getD cfg
  unless validEntry binding do
    reject "invalid_input" s!"Invalid build entry for {name}. Run theseus init --target {name}."
  let entry ← try
    Database.selectEntry (some (str binding "database")) none (some (num binding "entry"))
      (some (str binding "identity"))
  catch e =>
    let err := diagnostic e
    if pin.isOk && str err "status" == "stale" then
      reject "stale" s!"Build entry changed for {name}. Review choices and run init --target {name} --compile-commands PATH --entry INDEX"
        [("target",js name),("database",field binding "database"),("choices",field err "choices")]
    throw e
  return {
    rt, cfg, target := name, dir := (← IO.currentDir)/"verification"/name, entry,
    explicitTarget := target.isSome}

namespace Project

def revision (p : Project) := str p.decl "translation"

def reviewedQuery (p : Project) (digest : String) (timeout : Nat) : IO Query.Archive := do
  let old ← Query.review p.rt p.dir digest timeout
  unless old.selection == field (field p.cfg "targets") p.target &&
      field (field old.source "build") "entry" == p.entry do
    reject "stale" "The selected declaration or build entry differs from the reviewed one"
  return old

def summary (p : Project) : Json := obj <|
  [("target",js p.target),("entry",p.entry)] ++
  ["signature","file","line","result","key","translation"].map fun k => (k,field p.decl k)

private def selectLive (entry : Json) (query : String) (expectedBuild : Option String) : IO (Json × Func × Json) := do
  let ev ← Database.evidence entry
  if let some expected := expectedBuild then
    unless (← sha ev.compress) == expected do
      reject "stale" "Build inputs changed since discovery. Rerun catalog and review the selection."
  let (raw, fn) ← Frontend.Project.selectFunction entry query
  if (← Database.evidence entry) != ev then reject "stale" "Build changed during translation"
  return (raw,fn,ev)

private def translate (p : Project) (query : String) (expectedBuild : Option String := none) : IO (Project × Func) := do
  let (raw,fn,ev) ← selectLive p.entry query expectedBuild
  let decl := (without raw ["source"]).mergeObj (obj [("build",ev),("schema",js schema)])
  let code := "-- Theseus source " ++ (← sha decl.compress) ++ "\n" ++ str raw "source" ++
    "\ndef App.symbol : String := " ++ reprStr (str raw "key") ++ "\n"
  return ({p with code, decl := decl.setObjVal! "translation" (js (← sha code))}, fn)

def selectionArguments (entry decl : Json) (build : String) : List String :=
  ["--function",str decl "signature","--compile-commands",str entry "database",
   "--entry",toString (num entry "index"),"--tu",str entry "file","--expect-build",build]

/-- Narrow an interview without opening or registering a target. Inspect the
    layout, never use the current function's outputs as specification answers. -/
def suggestTransform (query : String) (path unit : Option String) (index : Option Nat)
    (kind : Option Transform) (examples expectedBuild : Option String) : IO Json := do
  let entry ← Database.selectEntry path unit index none
  let (decl,fn,ev) ← selectLive entry query expectedBuild
  let build ← sha ev.compress
  if let some why := kind.bind (·.signatureError? decl) then reject "unsupported" why
  let pool := Transform.all.filter fun k => (k.signatureError? decl).isNone
  if pool.isEmpty then reject "unsupported" "No in-place contract matches this C++ signature."
  let (plan,roles) ← Transform.discoverLayout fn
  let report ← Transform.suggest kind examples pool
  let source := obj ([("roles",toJson roles), ("slots",toJson plan.slots), ("entry",entry), ("build",js build)] ++
    ["signature","file","line","result","parameters"].map fun k => (k,field decl k))
  let report := report.setObjVal! "source" source
  let .ok args := report.getObjValAs? (List String) "arguments" | return report
  let preview := ["--preview"] ++ selectionArguments entry decl build ++ args
  return report.setObjVal! "previewArguments" (toJson preview)

private def selection (d : Json) := obj (["signature","key","result","file"].map fun k => (k,field d k))

private def selectedConfig (p : Project) : Json :=
  let targets := (field p.cfg "targets").setObjVal! p.target (selection p.decl)
  p.cfg.mergeObj (obj [("active",js p.target),("targets",targets)])

/-- Only a named target with its own build pin and declaration can be
    independent of the active name and the rest of the registry. Keep
    shared settings and unknown project fields in the fingerprint. -/
private def scope? (p : Project) (cfg : Json) : Option Json := do
  guard p.explicitTarget
  guard (!(cfg.getObjVal? "active").isOk || !(str cfg "active").isEmpty)
  let decl ← ((field cfg "targets").getObjVal? p.target).toOption
  let pin ← ((field cfg "targetEntries").getObjVal? p.target).toOption
  guard (decl.getObj?.isOk && validEntry pin)
  return obj [("settings",without cfg ["active","targets","targetEntries"]),
    ("target",js p.target), ("selection",decl), ("binding",pin)]

def sameConfig (p : Project) (cfg : Json) : Bool :=
  match p.scope? p.cfg with
  | some selected => p.scope? cfg == some selected
  | none => cfg == p.cfg

def inspect (p : Project) (query : Option String) : IO Json := do
  let some q := query | do
    discard <| Database.evidence p.entry
    return (status "candidates" [("entry",p.entry)]).mergeObj (← Frontend.Project.select p.entry none)
  let (s, _) ← p.translate q
  withConfigLock do
    let some cfg ← currentConfig | reject "stale" "Selection changed. Repeat inspect."
    unless p.sameConfig cfg do reject "stale" "Selection changed. Repeat inspect."
    -- Preserve sibling registrations made while translating.
    write configFile {s with cfg}.selectedConfig
  return ((status "selected" [("next",js s!"theseus generate --target {p.target}")]).mergeObj
    s.summary).mergeObj s.decl

/-- Re-translate the pinned declaration without comparing or changing the
    old import. A regression analysis intentionally examines a new body. -/
def reselect (p : Project) : IO (Project × Func) := do
  let sel := field (field p.cfg "targets") p.target
  if sel.isNull then reject "missing_input" "Run theseus inspect --function SIGNATURE --target NAME"
  let (p, fn) ← p.translate (str sel "signature")
  unless selection p.decl == sel do
    reject "stale" "Declaration changed. Repeat inspect." [("old",sel),("new",selection p.decl)]
  return (p, fn)

private def syncImport (p : Project) (generate apply : Bool) : IO Unit := do
  let imp := p.dir/"Imported.lean"
  let metadata := p.dir/"source.json"
  let present ← imp.pathExists
  if present != (← metadata.pathExists) then
    reject "stale" "Incomplete generated pair. Move Imported.lean and source.json aside and regenerate."
  if present then
    let old ← read metadata
    let text ← IO.FS.readFile imp
    if (← sha text) != str old "translation" then
      reject "stale" "Imported.lean edited. Move the generated pair aside and regenerate."
        [("diff",js (← difference text p.code))]
    if old == p.decl && text == p.code then return
    unless generate && apply do
      reject "stale" s!"Review changes and run theseus generate --apply --target {p.target}"
        [("diff",js (← difference text p.code)),("provenance",js (← difference old.pretty p.decl.pretty))]
  else if !generate then reject "missing_input" s!"Run theseus generate --target {p.target}"
  save imp p.code
  write metadata p.decl

def refresh (p : Project) : IO Project := do
  let (p, _) ← p.reselect
  p.syncImport false false
  return p

private def prepare (p : Project) (fn : Func) (contract : Selection) : IO Query.Template := do
  match contract with
  | .transform kind samples => kind.prepare samples p.decl fn
  | .query intent => Query.prepare intent p.decl fn
  | .draft =>
    let (spec, proof, choices) := draft p.decl
    return ⟨spec, proof, .null, choices⟩

private def materialize (p : Project) (template : Query.Template) (apply : Bool) : IO Json := do
  let files := [("Spec.lean",template.spec),("Proof.lean",template.proof)]
  let existing ← files.filterM fun (name, _) => (p.dir/name).pathExists
  if !template.report.isNull && existing.isEmpty then
    if (← (p.dir/"contract.lock.json").pathExists) || (← (p.dir/"tasks.json").pathExists) then
      reject "conflict" "This target already has a lock or proof tasks. Restore the author files or use a new target."
  else if !template.report.isNull then
    unless existing.length == files.length &&
        (← existing.allM fun (name, body) => do return (← IO.FS.readFile (p.dir/name)) == body) do
      reject "conflict" "Existing Spec.lean or Proof.lean differs or is missing. Choose a new target or keep editing this pair."
  p.syncImport true apply
  let mut created := #[]
  for (name, body) in files do
    unless existing.any (·.1 == name) do
      IO.FS.withFile (p.dir/name) .writeNew fun h => h.putStr body
      created := created.push name
  let report := if template.report.isNull then [] else [("contract",template.report)]
  return p.summary.mergeObj (status "generated" (report ++ [("created",toJson created),
    ("directory",js p.dir.toString),("choices",toJson template.review),
    ("next",js s!"theseus check --target {p.target} --json")]))

def generate (p : Project) (apply : Bool) (contract : Selection := .draft) : IO Json := do
  let (p, fn) ← p.reselect
  let template ← p.prepare fn contract
  withConfigLock do
    unless (← currentConfig).any p.sameConfig do reject "stale" "Selection changed. Repeat generate."
    p.materialize template apply

private def newTargetConfig (name : String) (dir : FilePath) : IO (Option Json) := do
  let before ← currentConfig
  let cfg := before.getD (obj [])
  if ((field cfg "targets").getObjVal? name).isOk ||
      ((← targetEntries cfg).getObjVal? name).isOk || (← dir.pathExists) then
    reject "conflict" s!"Target {name} already exists. Use a new name or continue with inspect or generate."
  return before

/-- Match a reviewed layout in one translation unit. Exact regeneration
    filters candidates. Only a subsequent check can establish the theorem. -/
def matchQuery (rt : Runtime) (archive : FilePath) (digest : String) (path unit : Option String)
    (index : Option Nat) (timeout : Nat) : IO Json := do
  let old ← Query.review rt archive digest timeout
  let entry ← Database.selectEntry path unit index none
  let before ← Database.evidence entry
  let file ← IO.FS.realPath archive
  let roles := old.query.roles
  let expected := obj [("name",js old.query.op.name), ("roles",toJson roles), ("slots",toJson old.query.slots)]
  let candidates ← Frontend.Project.mapDefinitions entry fun decl translateBody => do
    try
      Query.checkSignature decl
      let template ← Query.prepare ⟨old.query.op, old.query.samples⟩ decl (← translateBody)
      let row := decl.setObjVal! "contract" template.report
      if template.spec != old.spec then
        let rolesDiffer := field template.report "roles" != toJson roles
        let slotsDiffer := num template.report "slots" != old.query.slots
        return row.mergeObj (obj [("match",toJson false), ("reason",js "layout"),
          ("rolesDiffer",toJson rolesDiffer), ("slotsDiffer",toJson slotsDiffer)])
      let args := ["theseus","check-query","--function",str decl "signature",
        "--from-query",file.toString,"--expect-lock",digest,"--compile-commands",str entry "database",
        "--entry",toString (num entry "index"),"--tu",str entry "file","--json"]
      return row.mergeObj (obj [("match",toJson true), ("reason",js "compatible"), ("argv",toJson args)])
    catch e =>
      let err := diagnostic e
      unless ["unsupported","ambiguous","missing_input","invalid_input"].contains (str err "status") do throw e
      return decl.mergeObj (obj [("match",toJson false), ("reason",js "unsupported"),
        ("message",field err "message")])
  old.checkCurrent archive
  unless (← Database.evidence entry) == before do reject "stale" "Build changed while matching candidates"
  let count := (candidates.filter (fun row => field row "match" == toJson true)).size
  return status "candidates" [("entry",entry), ("reviewedLock",js digest), ("expected",expected),
    ("candidates",.arr candidates), ("compatible",toJson count),
    ("message",js s!"{count} compatible layouts. Run check-query to verify behavior.")]

private def transfer (old : Query.Archive) (decl : Json) (fn : Func) : IO Query.Template := do
  let template ← Query.prepare ⟨old.query.op, old.query.samples⟩ decl fn
  unless template.spec == old.spec do
    reject "unsupported" "The new argument roles or private slot budget would change the reviewed spec."
      [("diff",js (← difference old.spec template.spec)), ("contract",template.report)]
  return template

/-- A portable check uses a private configuration but real local build
    evidence. Final replay will reselect the same local declaration. -/
def forQuery (rt : Runtime) (work : FilePath) (old : Query.Archive) (query : String)
    (path unit : Option String) (index : Option Nat) : IO Project := do
  let entry ← Database.selectEntry path unit index none
  let cfg ← configure none entry (some "query")
  let initial : Project := {
    rt, cfg, target := "query", dir := work/"target", entry, configPath := work/"project.json"}
  let (p, fn) ← initial.translate query
  discard <| transfer old p.decl fn
  let selected := p.selectedConfig
  IO.FS.createDir p.dir
  write p.configPath selected
  return {p with cfg := selected}

/-- Run the normal checker against the exact preview contents. The project
    config and all sources live under a private temporary directory. -/
private def trial (p : Project) (template : Query.Template) (check : Project → IO Json) : IO Json :=
  IO.FS.withTempDir fun work => do
    let tmp := {p with cfg := p.selectedConfig, dir := work/"target", configPath := work/"project.json"}
    IO.FS.createDir tmp.dir
    write tmp.configPath tmp.cfg
    discard <| tmp.materialize template false
    let report ← check tmp
    -- Goal identifiers and snapshots cannot be reused outside this trial.
    return without report ["snapshot","goals","proposals"]

/-- Translate once, before creating a target. A failed selection or unsupported
    contract must not change the active target or the shared build entry. -/
def start (rt : Runtime) (name query : String) (path unit : Option String) (index : Option Nat)
    (contract : Selection) (preview : Bool) (archive : Option Query.Archive := none)
    (expectedBuild : Option String := none)
    (checkPreview : Option (Project → IO Json) := none) : IO Json := do
  checkTarget name
  let dir := (← IO.currentDir)/"verification"/name
  let before ← newTargetConfig name dir
  let entry ← Database.selectEntry path unit index none
  let cfg ← configure before entry name
  let initial : Project := {rt, cfg, target := name, dir, entry}
  let (p, fn) ← initial.translate query expectedBuild
  let template ← match archive with
    | none => p.prepare fn contract
    | some old => transfer old p.decl fn
  let provenance := match archive with
    | none => obj []
    | some old => obj [("reviewedLock",js old.digest),("originalTranslation",js old.translation),
      ("originalSelection",old.selection),("review",js "statement-only")]
  if preview then
    let answer := (p.summary.mergeObj provenance).mergeObj (status "preview" [
      ("spec",js template.spec),("proof",js template.proof),
      ("contract",template.report),("choices",toJson template.review)])
    let some check := checkPreview | return answer
    let report ← p.trial template check
    if str report "status" != "checked" then return answer.mergeObj report
    return answer.setObjVal! "check" report
  withConfigLock do
    -- Merge independent registrations made while translating this definition.
    let cfg ← configure (← newTargetConfig name dir) entry name
    IO.FS.createDirAll "verification"
    IO.FS.createDir dir
    let answer ← p.materialize template false
    write configFile {p with cfg}.selectedConfig
    return answer.mergeObj provenance

def projectFiles (p : Project) : IO (Array FilePath) := do
  let files := (← p.dir.readDir).map (·.path)
  return (files.filter (fun f => ["lean","json"].contains (f.extension.getD ""))).qsort
    (fun a b => a.toString < b.toString)

/-- Hash the live selection, including during a long-lived session.
    Implicit and unpinned requests retain the full configuration file. -/
def hashInputs (p : Project) (files : Array FilePath) : IO String := do
  if (p.scope? p.cfg).isSome then
    let some selected := p.scope? (← read p.configPath)
      | reject "stale" "Target selection or build pin changed. Reload the target."
    return ← sha ((← hashFiles files) ++ selected.compress)
  hashFiles (files.push p.configPath)

def snapshotWith (p : Project) (tools : String) : IO String := do
  let files ← p.hashInputs (← p.projectFiles)
  sha (files ++ tools)

def snapshot (p : Project) : IO String := do
  p.snapshotWith (← p.rt.toolId false)

def current (p : Project) (snap : String) : IO Unit := do
  if (← Database.evidence p.entry) != field p.decl "build" || (← p.snapshot) != snap ||
      !p.sameConfig (← read p.configPath) || (← read (p.dir/"source.json")) != p.decl ||
      (← IO.FS.readFile (p.dir/"Imported.lean")) != p.code then
    reject "stale" "Project changed during the request. Retry on the latest version."

def modules (p : Project) : IO (List String) := do
  if ← (p.dir/"tasks.json").pathExists then return ← Tasks.order p.dir
  let names := (← p.projectFiles).toList.filterMap fun f =>
    if f.extension == some "lean" then f.fileStem else none
  let middle := names.filter fun n => !["Imported","Proof","Spec"].contains n
  return ["Imported","Spec"] ++ middle ++ ["Proof"]

private def withoutNotes (s : String) :=
  String.join <| (s.splitOn "\n").map fun l =>
    String.ofList (((l.splitOn "--").headD "").toList.filter (!·.isWhitespace))

def locked (p : Project) (b : Build) (action snap : String) : IO Json := do
  let path := p.dir/"contract.lock.json"
  let spec ← IO.FS.readFile (p.dir/"Spec.lean")
  let initial := (draft p.decl).1
  let body := withoutNotes spec
  let placeholder := if initial.contains "def objective" then
      (initial.splitOn "def objective").drop 1 |>.headD "" |>.splitOn "\n" |>.headD ""
    else (initial.splitOn "def Claim").drop 1 |>.headD "" |>.splitOn "\n\n" |>.headD ""
  if spec.contains draftMarker || body == withoutNotes initial ||
      (!placeholder.isEmpty && body.contains (withoutNotes placeholder)) then
    reject "draft" "State the intended property in Spec.lean and remove THESEUS_DRAFT before locking."
  let tasks ← if ← (p.dir/"tasks.json").pathExists then read (p.dir/"tasks.json") else pure Json.null
  let statement ← b.statement
  let boundary ← b.trust #["--statement"]
  unless str boundary "format" == "theseus.trust/v1" &&
      ["semantic","library"].contains (str boundary "profile") do
    reject "rejected" "Missing statement boundary"
  let tools ← if str boundary "profile" == "semantic" then p.rt.semanticTools else pure b.tools
  let item := obj [("schema",js schema),("selection",selection p.decl),("build",field p.decl "build"),
    ("translation",js p.revision),("spec",js spec),("statement",statement),("tasks",tasks),
    ("boundary",boundary),("elaboratedProgram",js (← objectHash (b.work/"Imported.olean"))),
    ("elaboratedSpec",js (← objectHash (b.work/"Spec.olean"))),
    ("assumptions",toJson ["propext","Classical.choice","Quot.sound"]),("tools",js tools)]
  let hash ← sha item.compress
  p.current snap
  let answer := status "locked" [("lock",js hash),("statement",statement),("boundary",boundary)]
  if ← path.pathExists then
    let old ← read path
    if old == item then return answer
    let sourceFields := ["build","translation","elaboratedProgram"]
    let sourceOnly := without old sourceFields == without item sourceFields
    let cmd := if sourceOnly then "--update-source" else "--revision"
    let delta ← difference old.pretty item.pretty
    unless action == cmd do
      reject "stale" s!"Target drift. Compare and explicitly accept with theseus lock {cmd}"
        [("diff",js delta),("proposed",js hash)]
    write (p.dir/"history"/((← sha old.compress) ++ ".json")) old
    write path item
    return answer.setObjVal! "diff" (js delta)
  if action != "lock" then reject "missing_input" "Review the claim and run theseus lock"
  write path item
  return answer

end Project
end Theseus.Terminal
