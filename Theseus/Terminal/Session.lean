import Theseus.Terminal.Server
import Theseus.Terminal.Feedback

/-! Snapshots are immutable Lean source plus diagnostic barriers. All speculative
    edits live in a private worker. They never replace the disk source implicitly. -/
namespace Theseus.Terminal.Session
open Lean System

structure State where
  text : String
  report : Json

structure Context where
  project : Project
  build : Build
  server : Server.Live
  prerequisites : String
  disk : String
  root : State
  branches : List (String × State) := []
  previous : Option State := none

private def deps (p : Project) : IO String := do
  let files := (← p.projectFiles).filter fun f => f.fileName != some "Proof.lean"
  p.hashInputs files

private def observe (p : Project) (b : Build) (s : Server.Live) (text snap : String) : IO State := do
  let start ← IO.monoMsNow
  let (msgs,v) ← s.observe text
  let elapsed := (← IO.monoMsNow) - start
  let ok := !(msgs.any (str · "severity" == "error"))
  let result ← feedback p "Proof" text snap msgs ok
  let extra := obj [("workerVersion",toJson v),("barrier_ms",toJson elapsed),
    ("profile",.arr b.profile)]
  return ⟨text,(result.mergeObj p.summary).mergeObj extra⟩

private def stopFile (p : Project) : FilePath :=
  ".theseus" / ("cancel-" ++ p.target)

def cancel (p : Project) : IO Json := do
  save (stopFile p) "cancel"
  return status "cancelling"

private def close (c : Context) : IO Unit := do
  c.server.abort
  IO.FS.removeDirAll c.build.work

-- A missing optional selector means "use the current focus". A malformed
-- selector must never be treated as an omission, especially on replay.
private def validateRequest (req : Json) : IO Unit := do
  let .ok fields := req.getObj? | reject "invalid_input" "Expected a request object"
  let op := str req "op"
  let keys ← match op with
    | "state" | "branches" | "goals" | "profile" | "fork" | "diff" => pure ["from"]
    | "why" | "explain" => pure ["goal","from"]
    | "inspect" => pure ["line","file","position","path","from"]
    | "suggest" => pure ["goal","laws","from"]
    | "ask" => pure ["goal","question","from"]
    | "step" | "try" => pure ["goal","tactic","from"]
    | "commit" | "abandon" => pure ["from"]
    | "replay" | "reload" | "close" => pure []
    | _ => reject "invalid_input" "Unknown session operation. See theseus doctor --json."
  for (key,v) in fields do
    unless ["op","schema","compact"].contains key || keys.contains key do
      reject "invalid_input" s!"Unexpected field {key} on {op}"
    let ok := match key with
      | "schema" => v == js schema
      | "compact" => v.getBool?.isOk
      | "line" => num req key > 0
      | "position" => ["before","after","unspecified"].contains (str req key)
      | "laws" => (fromJson? (α := List String) v).isOk
      | _ => !(str req key).trimAscii.isEmpty
    unless ok do reject "invalid_input" s!"Invalid {key} for {op} in {schema}"
  for key in ["tactic","question"] do
    if keys.contains key && !fields.contains key then reject "invalid_input" s!"Missing {key}"
  if ["commit","abandon"].contains op && !fields.contains "from" then
    reject "invalid_input" "Choose a fork with from"

private def start (p : Project) (timeout : Nat) (fresh : Bool) : IO Context := do
  let snap ← p.snapshot
  let prereqs ← deps p
  let dir ← IO.FS.createTempDir
  try
    let cache := if fresh then none else some (FilePath.mk ".theseus/cache"/p.target)
    let mut b : Build := {rt := p.rt, dir := p.dir, work := dir, tools := ← p.rt.toolId false, cache, timeout}
    for name in (← p.modules).dropLast do
      let (next,ok) ← b.compile name
      b := next
      unless ok do throw (IO.userError (← answerFor b p name snap false).compress)
    let text ← IO.FS.readFile (p.dir/"Proof.lean")
    let stop := stopFile p
    if ← stop.pathExists then IO.FS.removeFile stop
    let s ← Server.start b stop
    let root ← try
      let r ← observe p b s text snap
      p.current snap
      pure r
    catch e =>
      s.abort
      throw e
    return ⟨p,b,s,prereqs,snap,root,[],none⟩
  catch e =>
    IO.FS.removeDirAll dir
    throw e

private def Context.sync (c : Context) : IO Context := do
  let p := c.project
  let tools ← p.rt.toolId false
  if (← deps p) != c.prerequisites || tools != c.build.tools then
    reject "stale" "Prerequisites or SDK changed. Use reload after regenerating the import."
  let snap ← p.snapshotWith tools
  if c.disk == snap then
    p.current snap
    return c
  let text ← IO.FS.readFile (p.dir/"Proof.lean")
  let root ← observe p c.build c.server text snap
  p.current snap
  return {c with disk := snap,root,branches := [],previous := some c.root}

private def argument (s : String) : Bool :=
  s.toNat?.isSome || ((s.splitOn ".").all valid && !["by","do","where","let","in","run_tac",
    "sorry","admit","native_decide","unsafe","term_elab"].contains s)

private def tactic (text : String) : IO String := do
  if ["assumption","omega","rfl","decide","constructor","simp","contradiction","skip",
      "cpp_scalar_body","cpp_scalar_run","cpp_scalar_step","cpp_vc_run","cpp_vc_auto",
      "cpp_vc_step","cpp_vc_store","cpp_scope_cleanup","cpp_scope_step"].contains text then return text
  let cmd :: args := text.splitOn " " | reject "unsupported" "Missing tactic"
  unless ["exact","apply","intro","unfold","cpp_scalar_enter","cpp_range_enter","cpp_vc_next"].contains cmd &&
      !args.isEmpty && args.length ≤ 12 && args.all argument do
    reject "unsupported" "Use one supported step or edit Proof.lean directly. See Terminal.md."
  return text

private def question (q : String) : IO String := do
  -- A small expression language for typed local queries. It excludes command
  -- separators, quotation, notation declarations and embedded tactics.
  let tokens := q.splitToList (fun ch => !(ch.isAlphanum || ch == '_'))
  unless !q.isEmpty && q.length ≤ 512 && q.toList.all (fun ch => ch.isAlphanum ||
      " ._()[]!?+-*/%=<>≤≥≠¬∧∨↑".contains ch) && !(q.contains "--") && !(q.contains "/-") &&
      !(q.contains ":=") && !tokens.any (fun t =>
        ["by","do","sorry","admit","run_tac","unsafe","where","let","match"].contains t) do
    reject "unsupported" "Use a single local arithmetic or logical proposition"
  return q

private def patch (s : State) (g : Json) (action : String) : IO String := do
  let line := num g "line"
  let lines := (s.text.splitOn "\n").toArray
  let some anchor := lines[line-1]? | reject "missing_goal" "No checkpoint at this line"
  unless anchor.trimAscii.startsWith "cpp_inspect" do
    reject "unsupported" "Place cpp_inspect on a line of its own at the desired proof point."
  let mut endLine := line
  for l in lines.extract line lines.size do
    if !l.trimAscii.startsWith "| cpp_replay_at " && !l.trimAscii.startsWith "| cpp_probe_at " then break
    endLine := endLine+1
  let indent := (anchor.takeWhile Char.isWhitespace).toString ++ "  "
  let step := indent ++ "| cpp_replay_at " ++ (field g "path").compress ++ " => cpp_meter " ++ action
  return String.intercalate "\n" ((lines.insertIdx! endLine step).toList)

private def focus (s : State) (req : Json) : IO Json := do
  if !(str req "goal").isEmpty then return ← goalById s.report (str req "goal")
  let goals := rows s.report "goals"
  if goals.size == 1 then return goals[0]!
  reject "missing_goal" "Select a goal by id from state" [("choices",toJson (goals.map (field · "id")))]

private def trial (c : Context) (s : State) (g : Json) (action : String) : IO (State × Json) := do
  let text ← patch s g action
  let snap ← sha (c.disk ++ text)
  let test ← observe c.project c.build c.server text snap
  c.project.current c.disk
  let trials := (rows test.report "attempts").filter (num · "line" == num g "line")
  let prior := (rows s.report "attempts").filter (num · "line" == num g "line")
  let some t := trials.back? | reject "lean_error" "Trial did not elaborate" [("report",test.report)]
  unless trials.size == prior.size+1 && field t "before" == without g
      ["module","id","line","point","siblings","state"] do
    reject "stale" "Trial did not reproduce the complete selected context"
  return (test,t)

private def selectState (c : Context) (req : Json) : IO State := do
  let key := str req "from"
  if key.isEmpty then return c.root
  let some s := c.branches.lookup key | reject "stale" "Fork expired or was never checked"
  return s

private def remember (c : Context) (s : State) (data : Json) : Context × Json :=
  let id := str s.report "snapshot"
  let branches := ((id,s) :: c.branches.filter (·.1 != id)).take 32
  ({c with branches}, (s.report.mergeObj data).setObjVal! "fork" (js id))

private def probe (c : Context) (s : State) (req : Json) : IO (Context × Json) := do
  let goal ← focus s req
  if str req "op" == "ask" then
    let q ← question (str req "question")
    let label := "observed" ++ toString (num s.report "workerVersion")
    for negative in [false,true] do
      let prop := if negative then "¬ (" ++ q ++ ")" else "(" ++ q ++ ")"
      let step := s!"cpp_fact {label} : {prop} := by first | assumption | omega | decide | simp_all"
      let (test,t) ← trial c s goal step
      if field t "committed" == toJson true then
        let verdict := if negative then "refuted" else "proved"
        return remember c test (status verdict [("question",js q),("reference",js label),("step",js step),
          ("scope",goal),("evidence",field t "proof"),("remainingStatus",field test.report "status")])
    return (c,status "unknown" [("question",js q),("scope",goal)])
  let action ← tactic (str req "tactic")
  let (test,t) ← trial c s goal action
  if field t "committed" != toJson true then
    return (c,status "failed_attempt" [("failure",field t "failure"),("trial",t),
      ("unchanged",s.report),("barrier_ms",field test.report "barrier_ms")])
  let answer := obj [("trial",t),("patch",js (← difference c.root.text test.text))]
  return remember c test answer


private def compareStates (a b : State) : IO Json := do
  let old := rows a.report "goals"
  let new := rows b.report "goals"
  let mut matched := #[]
  for g in old do
    let key := without g ["id","line","state","siblings"]
    let hits := new.filter fun x => without x ["id","line","state","siblings"] == key
    let outcome := match hits.size with
      | 0 => "invalidated"
      | 1 => "same rendered context"
      | _ => "ambiguous"
    matched := matched.push (obj [("old",field g "id"),("matches",toJson (hits.map (field · "id"))),
      ("outcome",js outcome)])
  return status "compared" [("diff",js (← difference a.text b.text)),("goals",.arr matched),
    ("policy",js "Display only. New proofs always elaborate against the revised context.")]

private def request (c : Context) (req : Json) : IO (Context × Json) := do
  let c ← c.sync
  let p := c.project
  let s ← selectState c req
  let op := str req "op"
  match op with
  | "state" | "branches" | "goals" | "profile" => return (c,s.report)
  | "why" | "explain" => return (c,status "context" [("goal",← focus s req),("entry",p.entry)])
  | "suggest" =>
    let g ← focus s req
    let index := suggest g (rows s.report "proposals")
    let mut trials := #[]
    let mut actions := #[]
    for law in (rows req "laws").extract 0 3 do
      let .ok name := law.getStr? | reject "invalid_input" "Expected a project law by name"
      actions := actions.push (← tactic ("apply " ++ name))
    for law in rows index "typeMatches" do
      let name := str law "name"
      if argument name && !actions.contains ("apply " ++ name) then
        actions := actions.push ("apply " ++ name)
    for step in rows index "untried" do
      actions := actions.push (← tactic (← IO.ofExcept step.getStr?))
    for step in actions.extract 0 4 do
      let (test,t) ← trial c s g step
      let proof := field t "proof"
      let children := (rows test.report "goals").filter fun x =>
        (rows proof "requiredChildren").contains (field x "occurrence") && num x "line" == num g "line"
      trials := trials.push (obj [("tactic",js step),("accepted",field t "committed"),
        ("steps",toJson ((rows test.report "steps").filter fun item =>
          field item "occurrence" == field g "occurrence" &&
          (str item "step").endsWith ("cpp_meter " ++ step))),
        ("premises",toJson (children.map (field · "target"))),("error",field t "failure"),
        ("proof",proof),("barrier_ms",field test.report "barrier_ms")])
    return (c,(without index ["untried"]).setObjVal! "alternatives" (.arr trials))
  | "inspect" =>
    let line := num req "line"
    let file := str req "file"
    let path := str req "path"
    let when_ := str req "position"
    let exprs := (rows p.decl "occurrences").filter fun x =>
      (line == 0 || num x "line" == line) && (path.isEmpty || str x "path" == path) &&
        fileMatches file (str x "file")
    let goals := (rows s.report "goals").filter fun g =>
      let pt := field g "point"
      (line == 0 || num pt "line" == line) && (when_.isEmpty || str pt "position" == when_) &&
      (path.isEmpty && file.isEmpty || (rows pt "alternatives").any (fun x =>
        fileMatches file (str x "file") && (path.isEmpty || str x "path" == path)))
    return (c,(status "context" [("contexts",.arr goals),("occurrences",.arr exprs),
      ("scope",js "Separate proof checkpoints. A source line can map to several expressions.")]).mergeObj p.summary)
  | "try" | "step" | "ask" => probe c s req
  | "fork" => return remember c s (obj [])
  | "abandon" =>
    let remaining := c.branches.filter (·.1 != str req "from")
    return ({c with branches := remaining}, status "abandoned")
  | "diff" =>
    let prior := if (str req "from").isEmpty then c.previous.getD c.root else c.root
    return (c,← compareStates prior s)
  | "commit" =>
    if (str req "from").isEmpty || c.root.text == s.text then reject "invalid_input" "Choose a changed fork"
    unless ["checked","open"].contains (str s.report "status") do
      reject "rejected" "Only a checked step may be committed"
    -- Recheck the exact text in an ordinary Lean process before the atomic edit.
    let (b,ok) ← c.build.compile "Proof" (some s.text)
    let disk ← answerFor b p "Proof" (str s.report "snapshot") ok
    unless ["checked","open"].contains (str disk "status") &&
        !(rows disk "attempts").any (fun t => !(field t "failure").isNull) do
      reject "rejected" "The candidate did not replay" [("report",disk)]
    p.current c.disk
    save (p.dir/"Proof.lean") s.text
    let next ← c.sync
    return (next,(next.root.report.setObjVal! "edit" (js "committed")))
  | "replay" =>
    return (c,← p.check "replay" true c.build.timeout)
  | _ => reject "invalid_input" "Unknown operation. Use state, inspect, why, suggest, branches, ask, step, try, fork, abandon, diff, commit, reload, replay, profile or close."

private def briefGoal (g : Json) : Json :=
  let point := field g "point"
  let brief := without g ["expanded","locals","details","resources","declaration","matches"]
  let brief := if point.isNull then brief else brief.setObjVal! "point" (without point ["alternatives"])
  (brief.setObjVal! "target" (js ((str g "target").take 240).toString)).setObjVal!
    "bindings" (toJson ((rows g "locals").map (field · "name")))

private def concise (r : Json) : Json := Id.run do
  let mut out := without r ["entry","proposals","obligations","attempts","unchanged","profile","audit"]
  for key in ["goals","contexts"] do
    unless (field r key).isNull || str r "status" == "compared" do
      out := out.setObjVal! key (toJson ((rows r key).map briefGoal))
  for key in ["scope","goal"] do
    if (field r key).getObj?.isOk then out := out.setObjVal! key (briefGoal (field r key))
  if !(field r "trial").isNull then
    out := out.setObjVal! "trial" (without (field r "trial") ["before"])
  if !(field r "diagnostics").isNull then
    out := out.setObjVal! "diagnostics" (toJson ((rows r "diagnostics").map fun m =>
      obj [("pos",field m "pos"),("data",js ((str m "data").take 500).toString)]))
  return out

private def emit (r : Json) : IO Unit := do
  IO.println (r.setObjVal! "schema" (js schema)).compress
  (← IO.getStdout).flush

def run (p : Project) (timeout : Nat) (fresh : Bool) : IO Unit := do
  let mut ctx := some (← start p timeout fresh)
  let input ← IO.getStdin
  let interactive ← input.isTty
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok req := Json.parse line | do
      emit (status "invalid_input" [("message",js "Expected a JSON request")])
      continue
    try validateRequest req
    catch e =>
      emit (diagnostic e)
      continue
    let op := str req "op"
    let compact := ((field req "compact").getBool?).toOption.getD
      (interactive && !["why","explain","profile","inspect","suggest"].contains op)
    if op == "close" then
      emit (status "closed")
      break
    try
      if op == "reload" then
        if let some c := ctx then close c
        ctx := none
        let updated ← (← load p.rt (some p.target)).refresh
        let c ← start {updated with explicitTarget := p.explicitTarget} timeout fresh
        ctx := some c
        emit (if compact then concise c.root.report else c.root.report)
      else
        let some current := ctx | reject "interrupted" "No worker. Send reload."
        let (c,r) ← request current req
        ctx := some c
        emit (if compact then concise r else r)
    catch e =>
      let answer := diagnostic e
      if ["interrupted","budget_exhausted"].contains (str answer "status") then
        if let some c := ctx then close c
        ctx := none
      emit answer
  if let some c := ctx then close c

end Theseus.Terminal.Session
