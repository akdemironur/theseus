import Theseus.Terminal.Project

namespace Theseus.Terminal
open Lean System

def messageStatus (errors : Array Json) : String := Id.run do
  if errors.isEmpty then return "checked"
  let errors := errors.map (str · "data")
  if errors.any (fun d => d.contains "heartbeat" || d.contains "timeout" || d.contains "recursion depth") then
    return "budget_exhausted"
  if errors.any (fun d => d.contains "scalar inference" || d.contains "scalar analysis" ||
      d.contains "monotonicity requires" || d.contains "unsupported tactic") then
    return "unsupported_automation"
  if errors.all (·.contains "unsolved goals") then return "open"
  return "lean_error"

def fileMatches (query actual : String) : Bool :=
  query.isEmpty || query == actual || (FilePath.mk actual).fileName == some query

private def sourcePoint (p : Project) (text : String) (g : Json) : Json := Id.run do
  let marker := ((text.splitOn "-- @")[1]?.getD "").splitOn " "
  let mapped := (marker.headD "").toNat?
  let tag := ((str g "first").splitOn ":").reverse
  let line := mapped.getD ((tag[1]?.bind String.toNat?).getD 0)
  let origin := if mapped.isSome then "author" else if line == 0 then "unavailable" else "rule"
  let file := if mapped.isSome then str p.decl "file" else String.intercalate ":" (tag.drop 2).reverse
  let candidates := (rows p.decl "occurrences").filter (fun d =>
    line != 0 && num d "line" == line && fileMatches file (str d "file") &&
      (mapped.isNone || str d "key" == str p.decl "key"))
  return obj [("file",js file),("line",toJson line),("position",js (marker[1]?.getD "unspecified")),
    ("origin",js origin),("alternatives",.arr candidates)]

/-- Never collapse obligations from different occurrences just because the
    pretty-printed goals agree. Keep successful checkpoints separate from errors. -/
def feedback (p : Project) (moduleName text snapshot : String) (msgs : Array Json) (ok : Bool) :
    IO Json := do
  let lines := (text.splitOn "\n").toArray
  let mut errors := #[]
  let mut goals := #[]
  let mut candidates := #[]
  let mut attempts := #[]
  let mut details := #[]
  let mut costs := #[]
  for msg in msgs do
    let data := str msg "data"
    if str msg "severity" == "error" then
      errors := errors.push msg
      continue
    let .ok packet := Json.parse data | continue
    if !(str packet "candidate").isEmpty then candidates := candidates.push packet
    let line := num (field msg "pos") "line"
    let marker := lines[line-1]?.getD ""
    if !(field packet "stepHeartbeats").isNull then
      costs := costs.push (packet.mergeObj (obj [("module",js moduleName),("line",toJson line),
        ("step",js marker.trimAscii.toString)]))
    if num packet "schema" == 2 then
      let family := rows packet "remaining"
      let mut ids := #[]
      for g in family do
        -- Lean hygiene names contain private worker paths. The saved inputs,
        -- statement occurrence and checkpoint position identify the goal.
        -- A trial additionally checks the live target and entire telescope.
        let h ← sha (toJson [snapshot,moduleName,toString line,str g "occurrence"]).compress
        ids := ids.push (h.take 20).toString
      for g in family, id in ids do
        let info := obj [("id",js id),("module",js moduleName),("line",toJson line),
          ("point",sourcePoint p marker g),("siblings",toJson (ids.filter (· != id))),
          ("state",js (if ok then "checkpoint" else "focused"))]
        goals := goals.push (info.mergeObj g)
      for trial in rows packet "trials" do
        attempts := attempts.push (trial.setObjVal! "line" (toJson line))
    if num packet "schema" == 1 then details := details ++ rows packet "obligations"
  let mut code := messageStatus errors
  if !ok && code == "checked" then code := "lean_error"
  if attempts.any (fun a => !(field a "failure").isNull) && code == "checked" then code := "failed_attempt"
  let measured := costs.map fun item => Id.run do
    let line := num item "line"
    let some anchor := (attempts.filter (fun a => num a "line" < line)).back? | return item
    let anchorLine := num anchor "line"
    let some trial := (attempts.filter (num · "line" == anchorLine))[line - anchorLine - 1]? | return item
    unless (str item "step").startsWith "| cpp_replay_at " do return item
    let g := field trial "before"
    return item.mergeObj (obj [("occurrence",field g "occurrence"),("rule",field g "rule"),
      ("point", sourcePoint p (lines[anchorLine-1]?.getD "") g),
      ("dependencies",field (field trial "proof") "constants")])
  return status code [("snapshot",js snapshot),("module",js moduleName),("goals",.arr goals),
    ("diagnostics",.arr errors),("proposals",.arr candidates),("attempts",.arr attempts),
    ("obligations",.arr details),("steps",.arr measured)]

def answerFor (b : Build) (p : Project) (name snap : String) (ok : Bool) : IO Json := do
  let answer ← feedback p name (← IO.FS.readFile (b.work/(name ++ ".lean"))) snap (rows b.messages name) ok
  return (answer.mergeObj p.summary).setObjVal! "profile" (.arr b.profile)

def Project.check (p : Project) (op : String) (fresh : Bool) (timeout : Nat)
    (extra : Option (String × String) := none) (expectedLock : Option String := none) : IO Json :=
    IO.FS.withTempDir fun dir => do
  let snap ← p.snapshot
  let lock := ["lock","--revision","--update-source"].contains op
  let final := ["verify","replay","trust"].contains op
  let strong := final || lock
  let start ← IO.monoMsNow
  let tools ← p.rt.toolId strong
  let toolMs := (← IO.monoMsNow)-start
  let cache := if fresh || strong then none else some (FilePath.mk ".theseus/cache"/p.target)
  let mut b : Build := {rt := p.rt, dir := p.dir, work := dir, tools, cache, timeout}
  let modules ← if lock then pure ["Imported","Spec"] else p.modules
  let mut agreement := Json.null
  for name in modules do
    let (next,ok) ← b.compile name
    b := next
    unless ok do
      p.current snap
      return ← answerFor b p name snap false
    if name == "Spec" && strong then
      p.current snap
      agreement ← p.locked b op snap
      if lock then return p.summary.mergeObj agreement
      if let some expected := expectedLock then
        unless expected == str agreement "lock" do
          reject "stale" "Reviewed lock digest does not match" [("lock",field agreement "lock")]
  let mut result ← answerFor b p "Proof" snap true
  if final then
    let mut replay := modules
    if let some (name,source) := extra then
      if modules.contains name then reject "invalid_input" s!"Reserved checker module {name}"
      let (checked,ok) ← b.compile name source
      unless ok do
        p.current snap
        reject "rejected" s!"{name} failed to bind the requested evidence"
          [("diagnostics",field checked.messages name)]
      b := checked
      result := result.setObjVal! "extra_diagnostics" (field b.messages name)
      replay := replay ++ [name]
    let audit ← b.accept replay (← Tasks.required p.dir)
    result := (result.mergeObj audit).mergeObj (without agreement ["status"])
    result := result.setObjVal! "installation" (js tools)
    let boundary := field agreement "boundary"
    if str boundary "profile" == "semantic" then
      let report ← b.trust #["--check",(p.dir/"contract.lock.json").toString,str agreement "lock"]
      unless field report "statement" == boundary && str report "replay" == "empty-kernel" &&
          str report "translation" == p.revision do
        reject "rejected" "Independent replay did not confirm the approved boundary"
      result := result.setObjVal! "trust" report
    else if op == "trust" then
      reject "rejected" "Library contract. State the claim using Step p .all and reviewed model definitions."
        [("boundary",boundary),("lock",field agreement "lock")]
    let latest ← p.refresh
    unless latest.revision == p.revision && (← p.rt.toolId true) == tools do
      reject "stale" "Import or installed tools changed during verification"
  p.current snap
  return result.setObjVal! "tool_validation_ms" (toJson toolMs)

def goalById (state : Json) (id : String) : IO Json := do
  let #[g] := (rows state "goals").filter (str · "id" == id)
    | reject "missing_goal" "Unknown or stale goal. Read the latest goals." [("snapshot",field state "snapshot")]
  return g

def suggest (g : Json) (proposals : Array Json := #[]) : Json := Id.run do
  let ty := str g "target"
  let refs := rows g "refutations"
  let inductionGoal := str (field g "details") "role" == "invariant"
  unless refs.isEmpty do
    let why := proposals.filter fun p => refs.contains (field p "theorem")
    let advice := if inductionGoal then "Revise the invariant or its model before trying more tactics."
      else "Check the named refutations and the goal's hypotheses."
    return status "suggestions" [("goal",g),("untried",.arr #[]),("typeMatches",.arr #[]),
      ("refutations",toJson refs),("counterexamples",toJson why),("candidates",toJson [advice]),
      ("evidence", js "These theorems match the negated goal with no open premises. Check their dependencies before relying on them.")]
  let mut rules := ["assumption","rfl"]
  if ty == "Claim program" || ty == "App.Claim App.program" then
    rules := "unfold Claim" :: rules
  if ty.contains "≤" || ty.contains "<" || ty.contains "=" then rules := rules ++ ["omega"]
  if ty.contains "∧" then rules := "constructor" :: rules
  if ty.contains "Contract" then
    rules := (if (str g "expanded").contains "Scalar.Contract" then ["cpp_scalar_enter selected"]
      else ["cpp_range_enter selected"]) ++ rules
  if ty.contains "Runs" || ty.contains "Expression" then rules := ["cpp_vc_step","cpp_vc_auto"] ++ rules
  let mut notes := #[]
  if inductionGoal then
    rules := ["constructor"]
    notes := notes.push "Prove entry, preservation and exit for every allowed input."
  let mut rewrites := #[]
  if inductionGoal then
    let inv := str (field g "details") "candidate"
    for proposal in proposals do
      let law := field proposal "rewrite"
      if str law "name" == inv ++ ".spec" then
        rewrites := rewrites.push law
        notes := notes.push s!"Use simp only [{str law "name"}] to expose the learned predicate."
  if ty.contains "length" && ty.contains "<" then
    notes := notes.push "Consider bounding the index by the original length. Check entry and preservation."
  let index := if inductionGoal then
      [("Theseus.Interface.Induction","examples/terminal/search/discovery/Proof.lean")]
    else if ty.contains "Runs" || ty.contains "VC." || ty.contains "contents" then
      [("Theseus.Framework.VCMode","examples/terminal/restock/Proof.lean")]
    else if ty.contains "Run " || ty.contains "answer" || ty.contains "Claim" then
      [("Theseus.Framework.ScalarCall","examples/terminal/search/manual/Proof.lean")]
    else [("Theseus.Framework.Inspect","docs/TerminalProof.md")]
  return status "suggestions" [("goal",g),("untried",toJson rules),("candidates",toJson notes),
    ("rewrites",toJson rewrites),
    ("typeMatches",field g "matches"),
    ("examples",toJson (index.map fun (name,path) => obj [("module",js name),("path",js path)])),
    ("imports",toJson ["Theseus.Framework.Inspect","Theseus.Framework.ScalarCall","Theseus.Framework.VCMode"]),
    ("guide",js "docs/Terminal.md"),("evidence",js "Candidate only. Try it in this context to expose premises.")]

end Theseus.Terminal
