import Theseus.Terminal.Build
import Lean.Util.Diff

/-! File-based, typed task requests. Solutions are Lean source modules. No
    application objects, session metavariables or saved proof state cross
    process boundaries. The final checker re-elaborates the entire graph. -/
namespace Theseus.Terminal.Tasks
open Lean System

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def optionalFile (p : FilePath) : IO (Option String) := do
  if ← p.pathExists then return some (← IO.FS.readFile p)
  return none

private def diff (old new : String) : String :=
  Diff.linesToString (Diff.diff (old.splitOn "\n").toArray (new.splitOn "\n").toArray)

private structure Work where
  name : String
  needs : List String
  site : String
  exclusive : List String
  uses : List String
  forbid : List String
  deriving ToJson

private def Work.moduleName (w : Work) := "Task" ++ w.name
private def Work.file (w : Work) := w.moduleName ++ ".lean"
private def Work.signature (w : Work) : String :=
  String.intercalate " → " ((w.needs ++ [w.name]).map ("App." ++ ·))

private def strings (j : Json) (k : String) (mandatory := false) : IO (List String) := do
  unless mandatory || (j.getObjVal? k).isOk do return []
  let xs : List String ← IO.ofExcept (fromJson? (field j k))
  require (xs.eraseDups == xs && xs.all (!·.isEmpty)) s!"Expected unique {k} names"
  return xs

/-- Only named closed propositions can be split. Resource labels are an
    extra conservative check. Physical ownership remains a parent obligation. -/
private def manifest (j : Json) : IO (List Work) := do
  let obj ← IO.ofExcept j.getObj?
  let ts ← IO.ofExcept (field j "tasks").getObj?
  require (obj.size == 2 && field j "version" == toJson 1 && !ts.isEmpty)
    "Expected tasks.json version 1 and nonempty tasks object"
  let mut pending := []
  let mut rights : List (String × String) := []
  for (name, v) in ts do
    require (valid name && (name.take 1).toString.toList.all Char.isUpper)
      s!"Expected a capitalized Lean identifier, found {name}"
    let fields ← IO.ofExcept v.getObj?
    require (!fields.contains "shared")
      s!"{name}: keep shared unknowns in one theorem or fix them in Spec.lean"
    for (field, _) in fields do
      require (["needs","site","exclusive","uses","forbid"].contains field)
        s!"{name}: unsupported task field {field}"
    let site ← IO.ofExcept (field v "site").getStr?
    require (!site.trimAscii.isEmpty) s!"{name}: expected a source site"
    let needs ← strings v "needs" true
    for dep in needs do
      require (ts.contains dep) s!"{name}: declare missing lemma App.{dep} in Spec.lean and tasks.json"
    let exclusive ← strings v "exclusive"
    for right in exclusive do
      if let some owner := rights.lookup right then
        throw (IO.userError s!"{name} and {owner} both claim exclusive {right}")
      rights := (right, name) :: rights
    let uses ← strings v "uses"
    let forbid ← strings v "forbid"
    for c in uses ++ forbid do
      require ((c.splitOn ".").all valid) s!"{name}: invalid Lean dependency {c}"
    pending := (⟨name, needs, site, exclusive, uses, forbid⟩ : Work) :: pending
  -- Kahn's algorithm with a stable lexicographic tie break.
  let mut sorted : List Work := []
  while !pending.isEmpty do
    let names := sorted.map Work.name
    let (ready, rest) := pending.partition fun w => w.needs.all names.contains
    require (!ready.isEmpty) s!"Circular justification among {pending.map Work.name}"
    sorted := sorted ++ ready.reverse
    pending := rest
  return sorted

/-- Keep absence distinct from an explicitly invalid JSON null. -/
def declared (dir : FilePath) : IO (Option Json) := do
  let path := dir/"tasks.json"
  if ← path.pathExists then return some (← read path)
  return none

/-- Check just the graph bound to a statement, before answers exist. -/
def validate (tasks : Option Json) : IO Unit := do
  if let some j := tasks then discard <| manifest j

private abbrev Files := List (String × String)
private def share := ["Imported.lean", "Spec.lean", "tasks.json"]

private def readSources (dir : FilePath) (files : List String := share) : IO Files :=
  files.mapM fun (file : String) => do return (file, ← IO.FS.readFile (dir / file))

private structure Project where
  files : Files
  hashes : Json
  tasks : List Work
  revision : String
  parent : String
  tools : String

private def project (dir : FilePath) (revision : String) (tools := "") : IO Project := do
  let files ← readSources dir
  let hashes := Json.mkObj (← files.mapM fun (f,s) => do return (f, toJson (← sha s)))
  if !revision.isEmpty && str hashes "Imported.lean" != revision then
    reject "stale" "Imported.lean does not match the requested import revision"
  let tasks ← manifest (← IO.ofExcept (Json.parse ((files.lookup "tasks.json").getD "")))
  let parent ← sha (Json.arr #[toJson revision, hashes]).compress
  return ⟨files, hashes, tasks, revision, parent, tools⟩

private def request (p : Project) (w : Work) : Json :=
  (toJson w).mergeObj <| Json.mkObj [("schema", toJson 1), ("revision", toJson p.revision),
    ("public", p.hashes), ("parent", toJson p.parent), ("type", toJson w.signature),
    ("answer", toJson w.file), ("allowed_axioms", toJson ["propext", "Classical.choice", "Quot.sound"])]

private def names (ns : List String) := "[" ++ String.intercalate ", " (ns.map ("`" ++ ·)) ++ "]"

private def auditTemplate := include_str "TaskAudit.lean.in"

/-- Check the exact parameter order with ordinary Lean application.
    Assembly uses only those applications, with every predecessor closed.
    Repeat the import and axiom audit on the actual modules at acceptance. -/
private def link (p : Project) (tasks : List Work) (assemble : Bool) : String := Id.run do
  let mut out := "-- Generated by theseus task compose. Edit individual answers.\n" ++
    "-- Public inputs " ++ p.hashes.compress ++ "\nimport Lean\n"
  for w in tasks do out := out ++ s!"import {w.moduleName}\n"
  let mut entries := []
  for w in tasks do
    let n := w.name
    let needs := names (w.needs.map ("App." ++ ·))
    entries := s!"(`{w.moduleName},`Answers.{n},`App.{n},{needs},{names w.uses},{names w.forbid})" :: entries
  out := out ++ auditTemplate.replace "@ENTRIES@" (String.intercalate ", " entries.reverse)
  for w in tasks do
    let n := w.name
    out := out ++ s!"theorem TaskBindings.{n} : {w.signature} := @Answers.{n}\n"
    if assemble then
      let args := String.join (w.needs.map (" TaskResults." ++ ·))
      out := out ++ s!"theorem TaskResults.{n} : App.{n} := TaskBindings.{n}{args}\n"
  return out

private def receipt (dir : FilePath) (w : Work) := dir / ".tasks" / (w.name ++ ".json")

private def graph (dir : FilePath) (p : Project) : IO Json := do
  let mut rows := Json.mkObj []
  let mut missing : List (String × List String) := []
  for w in p.tasks do
    let log := receipt dir w
    let mut status := "missing"
    if let some answer ← optionalFile (dir / w.file) then
      status := "unchecked"
      if ← log.pathExists then
        let r ← read log
        if str r "parent" != p.parent || str r "tools" != p.tools ||
            str r "answer_hash" != (← sha answer) then
          status := "stale"
        else if str r "status" == "checked" then status := "closed"
        else if str r "status" == "rejected" then status := "rejected"
    let pending := (w.needs.flatMap (fun n => (missing.lookup n).getD [])).eraseDups.mergeSort
    if status == "closed" && !pending.isEmpty then status := "conditional"
    missing := (w.name, if status == "closed" then [] else w.name :: pending) :: missing
    let row := Terminal.status status [("type", toJson w.signature), ("open", toJson pending)]
    rows := rows.setObjVal! w.name ((toJson w).mergeObj row)
  return rows

/-- Compute the full source set again. No receipt can skip final elaboration. -/
def order (directory : FilePath) : IO (List String) := do
  unless ← (directory / "tasks.json").pathExists do return []
  let p ← project directory ""
  let expected := ["Imported", "Spec"] ++ p.tasks.map Work.moduleName ++ ["Tasks", "Proof"]
  let actual := (← directory.readDir).toList.filterMap fun f =>
    if f.path.extension == some "lean" then f.path.fileStem else none
  unless expected.mergeSort == actual.mergeSort do
    reject "missing" s!"Expected modules {expected}, found {actual.mergeSort}. Run task graph and task compose"
  unless (← IO.FS.readFile (directory / "Tasks.lean")) == link p p.tasks true do
    reject "stale" "Stale or edited Tasks.lean. Run task compose"
  return expected

def required (directory : FilePath) : IO (List String) := do
  unless ← (directory / "tasks.json").pathExists do return []
  let tasks ← manifest (← read (directory / "tasks.json"))
  return tasks.flatMap fun w => ["Answers." ++ w.name, "TaskResults." ++ w.name]


/-- Private search root and fresh processes, including independent kernel replay.
    Detached checking says nothing about freshness of a parent source tree. -/
private def check (rt : Runtime) (inputs : Files) : IO Json :=
  IO.FS.withTempDir fun tmp => do
    let mods := inputs.filterMap fun (file,_) =>
      if file.endsWith ".lean" then (FilePath.mk file).fileStem else none
    let mut b : Build := {rt, dir := tmp, work := tmp, tools := "fresh", cache := none}
    for name in mods do
      let (next, ok) ← b.compile name (inputs.lookup (name ++ ".lean"))
      b := next
      unless ok do
        return status "rejected" [("stage", js name), ("diagnostics", b.messages),
          ("profile", .arr b.profile)]
    let start ← IO.monoMsNow
    let replay ← b.run "leanchecker" mods.toArray
    unless replay.exitCode == 0 do
      return status "rejected" [("stage", js "replay"), ("message", js (replay.stdout ++ replay.stderr))]
    for (file,text) in inputs do
      if file.endsWith ".lean" then
        require ((← IO.FS.readFile (tmp/file)) == text) "Changed files in isolated task"
    return status "checked" [("replayed", toJson mods), ("diagnostics", b.messages),
      ("kernel_ms", toJson ((← IO.monoMsNow) - start)), ("profile", .arr b.profile)]

private def find (p : Project) (name : String) : IO Work := do
  let some w := p.tasks.find? (·.name == name) |
    reject "missing" s!"Unknown task {name}, choose from {p.tasks.map Work.name}"
  return w

/-- Elaborate the question before exporting it. Printed details are for the
    author. The checker uses the definitions themselves from the bundle. -/
private def describe (rt : Runtime) (p : Project) (w : Work) : IO Json :=
  IO.FS.withTempDir fun tmp => do
    let mut source := s!"import Spec\nset_option pp.all true\n#check ({w.signature} : Prop)\n"
    for n in w.needs ++ [w.name] do source := source ++ s!"#print App.{n}\n"
    let mut b : Build := {rt, dir := tmp, work := tmp, tools := "fresh", cache := none}
    for name in ["Imported","Spec","Question"] do
      let text := if name == "Question" then some source else p.files.lookup (name ++ ".lean")
      let (next,ok) ← b.compile name text
      unless ok do
        reject "rejected" s!"Cannot elaborate {w.signature}" [("diagnostics",next.messages)]
      b := next
    return toJson ((rows b.messages "Question").map (str · "data"))

private def exportTask (rt : Runtime) (p : Project) (name : String) (dst : FilePath) : IO Json := do
  let w ← find p name
  require (!(← dst.pathExists)) s!"Choose a new export directory, {dst} exists"
  let details ← describe rt p w
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.createDir dst
  for (f,text) in p.files do save (dst/f) text
  write (dst/"request.json") (request p w)
  write (dst/"question.json") details
  save (dst/w.file) s!"import Spec\n\ntheorem Answers.{name} : {w.signature} := by\n  skip\n"
  return status "exported" [("request", request p w), ("path", js dst.toString)]

private def compareTask (p : Project) (dir other : FilePath) : IO Json := do
  let old ← project other (str (← read (other/"request.json")) "revision") p.tools
  let mut changes := []
  for (k,s) in p.files do
    let prior := (old.files.lookup k).getD ""
    if prior != s then changes := (k, js (diff prior s)) :: changes
  return status "compared" [("changes", obj changes),
    ("before", ← graph other old), ("after", ← graph dir p)]

private def submit (rt : Runtime) (p : Project) (dir : FilePath)
    (selected : Option String) (fromDir : Option FilePath) (replace : Bool) : IO Json := do
  let mut tasks := p.tasks
  let mut target := "Tasks.lean"
  if let some name := selected then
    let w ← find p name
    tasks := [w]
    target := w.file
    if let some bundle := fromDir then
      let req ← read (bundle/"request.json")
      if req != request p w || (← readSources bundle) != p.files then
        return status "stale" [("expected", request p w), ("received", req),
          ("message", js "Task revision changed, compare with task diff and re-export")]
  let src := fromDir.getD dir
  let missing ← tasks.filterM fun w => do return !(← (src/w.file).pathExists)
  unless missing.isEmpty do
    return status "missing" [("missing", toJson (missing.map Work.name)), ("nodes", ← graph dir p)]
  let solutions ← readSources src (tasks.map Work.file)
  let inputs := p.files ++ solutions ++ [("Tasks.lean", link p tasks selected.isNone)]
  let proposed := (inputs.lookup target).getD ""
  let previous ← optionalFile (dir/target)
  let changed := previous != some proposed
  if let some old := previous then
    if changed && !replace then
      return status "blocked" [("diff", js (diff old proposed)),
        ("message", js "Review diff, then repeat with --replace to accept this alternative")]
  let result ← check rt inputs
  if (← readSources dir) != p.files || (← readSources src (tasks.map Work.file)) != solutions ||
      (← optionalFile (dir/target)) != previous || (← rt.toolId false) != p.tools then
    return status "stale" [("message", js "Inputs changed during task check")]
  let passed := str result "status" == "checked"
  if changed && passed then save (dir/target) proposed
  -- A failed alternative never displaces the current solution or its receipt.
  -- For a failed composition, attribute rejection only to the module which
  -- failed elaboration or the audit. Other answers may still be independent.
  let stage := str result "stage"
  for (w,(_,text)) in tasks.zip solutions do
    let blamed := stage == w.moduleName || (stage == "Tasks" &&
      (rows (field result "diagnostics") "Tasks").any fun m =>
        str m "severity" == "error" && (str m "data").startsWith s!"Task check [{w.moduleName}]")
    if passed || (blamed && (selected.isNone || !changed)) then
      write (receipt dir w) (obj [("status", field result "status"), ("parent", js p.parent),
        ("tools", js p.tools), ("answer_hash", js (← sha text))])
  let rows ← graph dir p
  let mut code := str result "status"
  if passed then
    match selected with
    | none => code := "composed"
    | some name => if str (field rows name) "status" == "conditional" then code := "conditional"
  return (result.setObjVal! "nodes" rows).setObjVal! "status" (js code)

def dispatch (rt : Runtime) (argv : List String) (directory : FilePath) (revision : String) :
    IO Json := do
  let tools ← rt.toolId false
  if let ["worker", path] := argv then
    let dir := FilePath.mk path
    let req ← read (dir/"request.json")
    if (str req "revision").isEmpty then reject "stale" "Missing task import revision"
    let p ← project dir (str req "revision") tools
    return ← submit rt p dir (some (str req "name")) (some dir) false
  let p ← project directory revision tools
  match argv with
  | ["graph"] => return status "graph" [("nodes", ← graph directory p)]
  | ["diff", path] => compareTask p directory path
  | ["export", name, "--out", path] => exportTask rt p name path
  | ["compose"] => submit rt p directory none none false
  | ["compose", "--replace"] => submit rt p directory none none true
  | ["check", name] => submit rt p directory (some name) none false
  | ["check", name, "--from", path] => submit rt p directory (some name) (some path) false
  | ["check", name, "--from", path, "--replace"] => submit rt p directory (some name) (some path) true
  | _ => reject "invalid_input" "Expected task graph | export NAME --out DIR | worker DIR | check NAME [--from DIR [--replace]] | compose [--replace] | diff DIR"

def run (argv : List String) (directory : FilePath) (revision : String) : IO Json := do
  dispatch (← runtime) argv directory revision

end Theseus.Terminal.Tasks
