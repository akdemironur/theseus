import Theseus.Terminal.QueryExamples
import Theseus.Terminal.Feedback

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
  obj (kind.metadata ++ [
    ("name",js kind.name), ("family",js "transform"), ("profile",js "library"),
    ("arguments",toJson ["--transform",kind.name]), ("requiresKey",toJson kind.isKeyed),
    ("interview",js "--infer-transform"), ("domain",js kind.domain),
    ("objective",js kind.description), ("suggestedExamples",toJson kind.suggestedExamples),
    ("boundaryExamples",toJson kind.boundaryExamples), ("effectExample",kind.effectExample.json)])

def catalog : Thunk Json := Thunk.mk fun _ =>
  let queries := (Query.keyedModes ++ Query.sliceModes).map query
  let transforms := Transform.all.map transform
  let all := queries ++ transforms
  status "suggestions" [
    ("message",js s!"{all.length} named contracts, {queries.length} queries and {transforms.length} transforms"),
    ("count",toJson all.length), ("contracts",toJson all)]

/-- Translate a body only after its declaration matches a supported shape.
    The result describes the layout. It cannot select a requirement. -/
private def candidate (entry : Json) (build : String) (decl : Json) (translateBody : IO Func) : IO Json := do
  let skip := fun reason msg => decl.mergeObj (obj
    [("supported",toJson false), ("reason",js reason), ("message",js msg)])
  let readOnly := Query.fitsSignature decl
  let mutableKinds := Transform.all.filter fun k => (k.signatureError? decl).isNone
  if !readOnly && mutableKinds.isEmpty then
    return skip "signature" "No named array contract for this signature."
  try
    let fn ← translateBody
    let (roles,slots,paths,flag,names) ← if readOnly then do
      let (plan,roles) ← Query.discoverLayout fn
      let ops := if plan.arg.isEmpty then Query.sliceModes else Query.keyedModes
      let flag := if plan.arg.isEmpty then "--infer-slice" else "--infer-keyed"
      pure (roles,plan.slots,plan.paths.length,flag,ops.map (·.name))
    else do
      let (plan,roles) ← Transform.discoverLayout fn
      pure (roles,plan.slots,plan.paths.length,"--infer-transform",mutableKinds.map (·.name))
    let selection := Project.selectionArguments entry decl build
    let spec := if readOnly then [] else selection
    return decl.mergeObj (obj [("supported",toJson true),
      ("family",js (if readOnly then "query" else "transform")),
      ("profile",js (if readOnly then "semantic" else "library")),
      ("roles",toJson roles), ("slots",toJson slots), ("symbolicPaths",toJson paths),
      ("contracts",toJson names),
      ("interview",js flag), ("argv",toJson (["theseus","spec",flag,"--json"] ++ spec)),
      ("previewArguments",toJson (["--preview",flag] ++ selection))])
  catch e =>
    let err := diagnostic e
    unless ["unsupported","ambiguous","missing_input","invalid_input"].contains (str err "status") do throw e
    return skip "layout" (str err "message")

private def inspectUnit (entry : Json) (evidence : IO Json) : IO Json := do
  let before ← evidence
  let build ← sha before.compress
  let items ← Frontend.Project.mapDefinitions entry (candidate entry build)
  unless (← evidence) == before do reject "stale" "Build changed during catalog discovery"
  let count := (items.filter fun item => field item "supported" == toJson true).size
  return status "candidates" [("entry",entry), ("build",js build), ("candidates",.arr items),
    ("count",toJson items.size), ("compatible",toJson count),
    ("message",js s!"{count} of {items.size} definitions have a supported layout. No proof has been checked.")]

def forUnit (path : Option String) (unit : String) (index : Option Nat) : IO Json := do
  let entry ← Database.selectEntry path (some unit) index none
  inspectUnit entry (Database.evidence entry)

private def scanUnit (choice : Json) (prepare : IO (Json × IO Json)) :
    IO (Json × Array Json) := do
  let label := obj [("index",field choice "index"), ("file",field choice "file")]
  try
    let (entry,evidence) ← prepare
    let result ← inspectUnit entry evidence
    let (tasks,skipped) := (rows result "candidates").partition fun row =>
      field row "supported" == toJson true
    let unit := (without result ["candidates","entry","message"]).mergeObj label
    return (unit.setObjVal! "skipped" (.arr skipped),tasks)
  catch e =>
    let err := diagnostic e
    if str err "status" == "stale" then throw e
    return (label.mergeObj (obj [("status",field err "status"), ("message",field err "message")]),#[])

private structure Priority where
  paths : Nat
  slots : Nat
  file : String
  line : Nat
  column : Nat
  signature : String
  index : Nat
  deriving Ord

private def priority (row : Json) : Priority :=
  ⟨num row "symbolicPaths",num row "slots",str row "file",num row "line",
    num row "column",str row "signature",num row "entryIndex"⟩

private def occupiedTargets : IO (Std.HashSet String) := do
  let mut names : Std.HashSet String := {}
  if ← configFile.pathExists then
    let cfg ← read configFile
    for key in ["targets","targetEntries"] do
      for (name,_) in pairs (field cfg key) do names := names.insert name
  let dir : System.FilePath := "verification"
  if ← dir.isDir then
    for item in ← dir.readDir do names := names.insert item.fileName
  return names

private def taskName (occupied : Std.HashSet String) (item : Json) (index ordinal : Nat) : String := Id.run do
  let stem := (str item "qualified").toList.take 48 |>.map fun c => if c.isAlphanum then c else '_'
  let base := s!"proof_{String.ofList stem}_{index}_{ordinal}"
  if !occupied.contains base then return base
  for n in [:occupied.size] do
    let name := s!"{base}_v{n+2}"
    if !occupied.contains name then return name
  return base

/-- Resolve the requirement before looking at any C++ definition. The presence
    of after distinguishes a buffer update, even when expected is null. -/
private def inferRequirement (file : String) : IO (Json × Option Selection) := do
  let data ← readExampleRows (some file)
  let has := fun (row : Json) (key : String) => (row.getObjVal? key).isOk
  for key in ["key","after"] do
    unless data.all (fun row => has row key == has data[0]! key) do
      reject "invalid_input" s!"Use {key} in every example or omit it throughout."
  if has data[0]! "after" then return ← Transform.suggestRows none (some file) data
  let kind : Query.NamedInterview := if has data[0]! "key" then .keyed else .slice
  let (report,intent) ← kind.inferRows (some file) data
  return (report,intent.map Selection.query)

private def matchTask (requirement entry task : Json) : Option Json := do
  let names := rows requirement "candidates"
  let matching := (rows task "contracts").filter names.contains
  guard (!matching.isEmpty)
  let task := task.setObjVal! "matchingContracts" (.arr matching)
  if str requirement "decision" != "unique" then return task
  let args ← (requirement.getObjValAs? (List String) "arguments").toOption
  let pin := Project.selectionArguments entry task (str task "build")
  let trial := ["theseus","start","--target",str task "target","--preview","--check","--json"] ++ pin ++ args
  return task.setObjVal! "trialArgv" (toJson trial)

/-- Try the same typed intent for every candidate. Do not read the examples
    again between attempts or derive a weaker contract from a failed proof. -/
private def runTrials (db : String) (units tasks : Array Json) (intent : Selection)
    (limit : Nat) : IO (Array Json × Nat) := do
  let rt ← runtime
  let mut checked := 0
  let mut result := tasks
  for i in [:min limit tasks.size] do
    let task := tasks[i]!
    let index := num task "entryIndex"
    let unit := units[index]!
    let check := fun (p : Project) => p.check "check" true 240
    let report ← try
      Project.start rt (str task "target") (str task "signature") (some db)
        (some (str unit "file")) (some index) intent true none (some (str task "build")) (some check)
    catch e =>
      let err := diagnostic e
      if str err "status" == "stale" then throw e
      pure err
    let trial ← if str report "status" == "preview" then do
      let feedback := field report "check"
      unless str feedback "status" == "checked" do
        reject "invalid_input" "Missing Lean result for preview"
      checked := checked + 1
      pure feedback
    else pure report
    let summary := obj ((pairs trial).filter fun (key,_) =>
      ["status","module","message","translation","diagnostics"].contains key)
    result := result.set! i (task.setObjVal! "trial" summary)
  return (result,checked)

/-- Preserve duplicate and header definitions under every compile command.
    Rank by planner costs. Neither the ranking nor a layout is proof evidence. -/
def forProject (path examples : Option String) (limit : Nat) : IO Json := do
  let interview ← examples.mapM inferRequirement
  let requirement := interview.map Prod.fst
  let trialIntent ← if limit == 0 then pure none else do
    let some (req,choice) := interview | reject "invalid_input" "Supply --examples FILE with --try N"
    let some intent := choice
      | reject "ambiguous_contract" "Answer the next question before trying proofs."
          (pairs (without req ["status"]))
    pure (some intent)
  let (db,results) ← Database.mapEntries path scanUnit
  let occupied ← occupiedTargets
  let mut count := 0
  let mut failed := 0
  let mut compatible := 0
  let mut tasks := #[]
  for (unit,items) in results do
    if str unit "status" != "candidates" then failed := failed + 1
    count := count + num unit "count"
    compatible := compatible + items.size
    let index := num unit "index"
    let entry := unit.setObjVal! "database" (js db.toString)
    for item in items, ordinal in [:items.size] do
      let target := taskName occupied item index ordinal
      let task := item.mergeObj (obj [
        ("entryIndex",toJson index), ("build",field unit "build"), ("target",js target)])
      if let some req := requirement then
        let some selected := matchTask req entry task | continue
        tasks := tasks.push selected
      else tasks := tasks.push task
  let keyed := tasks.map fun task => (priority task,task)
  let sorted := keyed.qsort (fun a b => compare a.1 b.1 == .lt)
  let ranked := sorted.mapIdx fun i (_,task) => task.setObjVal! "rank" (toJson (i + 1))
  let extra := requirement.toList.flatMap fun req =>
    [("requirement",req), ("matched",toJson ranked.size)]
  let units := results.map Prod.fst
  let (ranked,extra,message) ← if let some intent := trialIntent then do
    let (tested,checked) ← runTrials db.toString units ranked intent limit
    let attempted := min limit ranked.size
    let counts := [("attempted",toJson attempted), ("checked",toJson checked)]
    pure (tested,extra ++ counts,s!"{checked} of {attempted} Lean trials passed. No targets registered.")
  else pure (ranked,extra,"No proof has been checked.")
  return status "candidates" <| extra ++ [
    ("scope",js "project"), ("database",js db.toString),
    ("complete",toJson (failed == 0)), ("failed",toJson failed),
    ("count",toJson count), ("compatible",toJson compatible),
    ("ordering",toJson ["symbolicPaths","slots","file","line","column","signature","entryIndex"]),
    ("units",.arr units), ("tasks",.arr ranked),
    ("message",js s!"{compatible} of {count} definitions have a supported layout. {failed} of {results.size} build entries failed. {message}")]

def display (answer : Json) : IO Unit := do
  if str answer "status" == "ambiguous_contract" then
    IO.println s!"  Next question  {(field answer "question").compress}"
    return
  if str answer "scope" == "project" then
    let req := field answer "requirement"
    if !req.isNull then
      IO.println s!"  {num answer "matched"} compatible layouts for {(field req "candidates").compress}"
      if str req "decision" == "ambiguous" then
        IO.println s!"  Next question  {(field req "question").compress}"
      else IO.println "  Run trialArgv from the JSON output to review an individual preview."
    for unit in rows answer "units" do
      if str unit "status" != "candidates" then
        IO.println s!"  entry {num unit "index"}  {str unit "file"}  {str unit "status"}  {str unit "message"}"
    for task in rows answer "tasks" do
      let outcome := str (field task "trial") "status"
      let suffix := if outcome.isEmpty then "" else "  " ++ outcome
      IO.println s!"  {num task "rank"}. {str task "signature"}  entry {num task "entryIndex"}  {num task "symbolicPaths"} paths  {num task "slots"} slots  {str task "interview"}{suffix}"
    IO.println "Use catalog --project --json for target names and pinned preview arguments."
    return
  if str answer "status" == "candidates" then
    for item in rows answer "candidates" do
      let label := if field item "supported" == toJson true then
        s!"{str item "interview"}  {(field item "roles").compress}  {(rows item "contracts").size} contracts"
        else str item "message"
      IO.println s!"  {str item "signature"}  {label}"
    IO.println "Use --json for interview commands and preview arguments."
    return
  unless str answer "status" == "suggestions" do return
  for flag in ["--infer-keyed","--infer-slice","--infer-transform"] do
    let items := (rows answer "contracts").toList.filter fun item => str item "interview" == flag
    IO.println s!"\n  theseus spec {flag}  ({items.length})"
    for item in items do
      let args := (rows item "arguments").toList.map fun arg => arg.getStr?.toOption.getD ""
      IO.println s!"    {String.intercalate " " args}"
  IO.println "\nUse catalog --json for domains, objectives and example batches."

end Theseus.Terminal.ContractCatalog
