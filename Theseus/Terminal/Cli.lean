import Theseus.Terminal.Audit
import Theseus.Terminal.Session

namespace Theseus.Terminal
open Lean System

def commands := ["doctor","install","start","init","inspect","generate","check","goals","explain",
  "suggest","lock","review","verify","replay","trust","profile","task","session","cancel","audit","help"]

def guide := "Theseus terminal (theseus.project/v1)
  theseus doctor | install NEW_DIRECTORY [--with-model-laws]
  theseus start --target NEW --function SIGNATURE [--contract NAME] [--preview [--check]]
    Select a build with --compile-commands PATH, --tu FILE or --entry INDEX.
    Repeat a preview with --expect-build DIGEST to reject changed build inputs.
    Omit --contract to write your own spec. Templates are lower-bound and count-equal.
  theseus init [--target NAME] [--compile-commands PATH] [--tu FILE] [--entry INDEX]
  theseus inspect [--function SIGNATURE] [--target NAME]
  theseus generate [--apply | --contract NAME]
  theseus check [--changed | --fresh]         feedback only
  theseus goals | explain ID | suggest ID | profile
  theseus lock [--update-source | --revision] freeze the reviewed claim
  theseus review --expect-lock DIGEST [--bundle DIRECTORY]
    Rebuild the locked semantic statement independently, without loading a proof.
    A bundle checks archived inputs only. A target also checks the live C++ selection.
  theseus verify | replay                     fresh audit and kernel replay
  theseus trust [--expect-lock DIGEST]        require a semantic claim and independent replay
  theseus verify | replay | trust --bundle DIRECTORY [--expect-lock DIGEST]
  theseus session | cancel                    JSON lines, or interrupt a worker
  theseus audit                               assess the contract and its evidence
  theseus task graph | export | worker | check | compose | diff
Use --target NAME to override the active target. Use --json for protocol responses.
Read docs/Terminal.md for examples and failure codes."

structure Options where
  target : Option String := none
  file : Option String := none
  unit : Option String := none
  index : Option Nat := none
  query : Option String := none
  contract : Option String := none
  preview : Bool := false
  checkPreview : Bool := false
  apply : Bool := false
  fresh : Bool := false
  detail : Bool := false
  modelLaws : Bool := false
  timeout : Nat := 240
  lock : String := "lock"
  expectedLock : Option String := none
  expectedBuild : Option String := none
  bundle : Option String := none
  args : List String := []

private def validDigest (v : String) : Bool :=
  v.length == 64 && v.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def parse (op : String) (o : Options) : List String → IO Options
  | [] => pure o
  | "--target" :: v :: xs => parse op {o with target := v} xs
  | "--bundle" :: v :: xs => do
    unless ["verify","replay","trust","review"].contains op && !v.isEmpty && !v.startsWith "--" do
      reject "invalid_input" "Use verify, replay, trust or review --bundle DIRECTORY"
    parse op {o with bundle := some v} xs
  | "--expect-build" :: v :: xs => do
    unless op == "start" && validDigest v do
      reject "invalid_input" "Use start --expect-build with a lowercase SHA-256 digest from a preview"
    parse op {o with expectedBuild := some v} xs
  | "--expect-lock" :: v :: xs => do
    unless ["trust","verify","replay","review"].contains op && validDigest v do
      reject "invalid_input" "Expected --expect-lock followed by a lowercase SHA-256 digest"
    parse op {o with expectedLock := some v} xs
  | "--detail" :: xs => parse op {o with detail := true} xs
  | "--timeout" :: v :: xs => do
    let some t := v.toNat? | reject "invalid_input" "Use --timeout SECONDS"
    unless 0 < t && t ≤ 240 do reject "invalid_input" "Use 1..240 seconds"
    parse op {o with timeout := t} xs
  | "--entry" :: v :: xs => do
    let some n := v.toNat? | reject "invalid_input" "Use a numeric --entry"
    unless ["init","start"].contains op do reject "invalid_input" "Use init or start --entry INDEX"
    parse op {o with index := n} xs
  | "--tu" :: v :: xs => if ["init","start"].contains op then parse op {o with unit := v} xs else reject "invalid_input" guide
  | "--compile-commands" :: v :: xs =>
    if ["init","start"].contains op then parse op {o with file := v} xs else reject "invalid_input" guide
  | "--function" :: v :: xs =>
    if ["inspect","start"].contains op then parse op {o with query := v} xs else reject "invalid_input" guide
  | "--check" :: xs =>
    if op == "start" then parse op {o with checkPreview := true} xs else reject "invalid_input" guide
  | "--preview" :: xs =>
    if op == "start" then parse op {o with preview := true} xs else reject "invalid_input" guide
  | "--contract" :: v :: xs => do
    unless ["start","generate"].contains op && ["lower-bound","count-equal"].contains v do
      reject "invalid_input" "Use start or generate with --contract lower-bound or count-equal"
    parse op {o with contract := some v} xs
  | "--apply" :: xs => if op == "generate" then parse op {o with apply := true} xs else reject "invalid_input" guide
  | "--with-model-laws" :: xs =>
    if op == "install" && !o.modelLaws then parse op {o with modelLaws := true} xs
    else reject "invalid_input" "Use install NEW_DIRECTORY [--with-model-laws]"
  | "--fresh" :: xs => parse op {o with fresh := true} xs
  | "--changed" :: xs => parse op o xs
  | a :: xs =>
    if op == "lock" && ["--revision","--update-source"].contains a && o.lock == "lock" then
      parse op {o with lock := a} xs
    else if op == "task" || ["install","explain","suggest"].contains op && !a.startsWith "--" then
      parse op {o with args := o.args ++ [a]} xs
    else reject "invalid_input" s!"Unexpected argument {a}. Run theseus help."

private def options (op : String) (args : List String) : IO Options := do
  for flag in ["--target","--function","--entry","--tu","--compile-commands","--timeout","--expect-lock",
      "--expect-build","--bundle","--out","--contract","--preview","--check","--fresh","--changed","--apply"] do
    if args.count flag > 1 then reject "invalid_input" s!"Specify {flag} only once"
  if args.contains "--changed" && args.contains "--fresh" then
    reject "invalid_input" "Choose --changed or --fresh"
  if args.contains "--contract" && args.contains "--apply" then
    reject "invalid_input" "Use generate --apply separately to accept changes to Imported.lean"
  if args.contains "--target" && ["doctor","install"].contains op then
    reject "invalid_input" "Select a target with inspect --function SIGNATURE --target NAME"
  let o ← parse op {} args
  if o.checkPreview && !o.preview then reject "invalid_input" "Use start --preview --check"
  if op == "review" && o.target.isSome && o.bundle.isSome then
    reject "invalid_input" "Choose a project target or an archived directory"
  return o

def dispatch (op : String) (o : Options) : IO Json := do
  unless commands.contains op do reject "invalid_input" s!"Unknown command {op}. Run theseus help."
  let rt ← runtime
  if op == "doctor" then
    return (← rt.doctor).mergeObj (obj [("commands",toJson commands),("session",toJson
      ["state","goals","inspect","why","explain","suggest","branches","ask","step","try","fork","abandon",
       "diff","commit","reload","replay","profile","close"])])
  if op == "install" then
    let [dir] := o.args | reject "invalid_input" "Use install NEW_DIRECTORY [--with-model-laws]"
    return ← install rt dir o.modelLaws
  if op == "review" then
    let some digest := o.expectedLock | reject "invalid_input" "Supply the reviewed --expect-lock DIGEST"
    if let some path := o.bundle then return ← Review.review rt path digest o.timeout
    let p ← (← load rt o.target).refresh
    let snap ← p.snapshot
    let reviewed ← Review.review rt p.dir digest o.timeout
    p.current snap
    return reviewed.mergeObj p.summary
  if op == "start" then
    let some target := o.target | reject "invalid_input" "Use start --target NEW --function SIGNATURE"
    let some query := o.query | reject "invalid_input" "Supply --function SIGNATURE"
    if query.trimAscii.isEmpty || query.startsWith "--" then reject "invalid_input" "Supply --function SIGNATURE"
    let check := if o.checkPreview then some (fun (p : Project) => p.check "check" true o.timeout) else none
    return ← Project.start rt target query o.file o.unit o.index o.contract o.preview o.expectedBuild check
  if op == "init" then return ← init o.file o.unit o.index o.target
  if op == "task" && o.args.head? == some "worker" then
    return ← Tasks.dispatch rt o.args (← IO.currentDir) ""
  let p ← load rt o.target
  if op == "inspect" then return ← p.inspect o.query
  if op == "generate" then return ← p.generate o.apply o.contract
  if op == "cancel" then return ← Session.cancel p
  let p ← match o.bundle with
    | none => p.refresh
    | some dir => do
      unless ← (FilePath.mk dir).isDir do reject "missing_input" s!"Missing verification bundle {dir}"
      let dir ← IO.FS.realPath dir
      let p ← ({p with dir} : Project).refresh
      Review.checkPreview dir
      pure p
  if op == "task" then
    let answer ← Tasks.dispatch rt o.args p.dir p.revision
    discard p.refresh
    return answer
  if op == "session" then
    Session.run p o.timeout o.fresh
    return status "finished"
  if op == "audit" then return ← Audit.run p o.timeout
  let result ← p.check (if op == "lock" then o.lock else op) o.fresh o.timeout
    (expectedLock := o.expectedLock)
  if o.bundle.isSome then Review.checkPreview p.dir
  if ["explain","suggest"].contains op then
    let [id] := o.args | reject "invalid_input" s!"Expected {op} ID"
    let g ← goalById result id
    if op == "suggest" then return suggest g (rows result "proposals")
    return status "context" [("goal",g),("snapshot",field result "snapshot")]
  return result

def exitCode (code : String) : UInt32 :=
  if ["ready","installed","initialized","selected","candidates","preview","generated","locked","reviewed",
      "verified","checked","context","suggestions","graph","exported","compared","conditional",
      "composed","cancelling","audited"].contains code
    then 0 else if ["open","inconclusive"].contains code then 2 else 1

def envelope (answer : Json) := answer.setObjVal! "schema" (js schema)

private def printAnswer (op : String) (r : Json) : IO Unit := do
  let code := str r "status"
  IO.println <| String.intercalate "  " <|
    ([code, str r "signature", str r "theorem",str r "message"]).filter (!·.isEmpty)
  if !(str r "file").isEmpty then IO.println s!"{str r "file"}:{num r "line"}"
  let boundary := field r "boundary"
  if !boundary.isNull then
    IO.println s!"Contract {str boundary "profile"}  lock {str r "lock"}"
    if op == "trust" || op == "review" then
      IO.println s!"Model {str boundary "model"}  ({(rows boundary "modules").size} modules)"
      IO.println s!"Outside model {field boundary "outside"}  missing {field boundary "missing"}"
      if !(field r "trust").isNull then
        let proof := field (field r "trust") "proof"
        IO.println s!"Translation {str r "translation"}"
        IO.println s!"Axioms {field proof "axioms"}"
        IO.println s!"Empty-kernel replay passed for {num proof "declarations"} declarations"
  if code == "preview" then
    IO.println (str r "spec")
    IO.println (str r "proof")
    if str (field r "check") "status" == "checked" then
      IO.println "Lean checked the preview. No target was registered."
  if code == "reviewed" then IO.println (str r "spec")
  if ["inspect","init","start"].contains op then
    let e := field r "entry"
    if !e.isNull then IO.println s!"{str e "database"} [{num e "index"}] {str e "file"} {field e "flags"}"
  for key in ["diff","directory","next","log"] do
    unless (str r key).isEmpty do IO.println (str r key)
  for key in ["candidates","choices","diagnostics","chain","typeMatches","untried"] do
    for item in rows r key do
      let text := str item "data"
      if !text.isEmpty then IO.println (text.take 1000).toString
      else if !(str item "signature").isEmpty then IO.println (str item "signature")
      else IO.println item.compress
  for item in rows r "proposals" do
    IO.println s!"{str item "kind"} {str item "candidate"} {str item "status"}"
  for g in rows r "goals" do
    IO.println s!"{str g "id"}  {str g "state"}  {str g "first"}  ⊢ {(str g "target").take 200}"
    unless (rows g "refutations").isEmpty do
      IO.println s!"  Matching refutations {(field g "refutations").compress}"
  if op == "inspect" && code == "selected" then
    IO.println s!"result {field r "result"}  receiver {field r "receiver"}  key {field r "key"}"
  if code == "open" then
    if op == "start" then
      IO.println "The preview left open obligations. Register the draft to continue with goals or session."
    else IO.println "Inspect with theseus explain ID or use theseus session"
  if op == "profile" then
    for row in rows r "profile" do
      IO.println s!"{str row "module"}  {str row "action"}  {str row "reason"}  {num row "elapsed_ms"} ms  {field row "dependencies"}"
    for row in rows r "steps" do IO.println row.compress
  if ["doctor","task","explain","audit"].contains op then IO.println r.pretty

def cli (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let op :: rest := args.filter (· != "--json") | do
    IO.println (envelope (status "invalid_input" [("message",js guide)])).compress
    return 1
  if op == "help" || rest.contains "--help" then IO.println guide; return 0
  let r ← try dispatch op (← options op rest) catch e => pure (diagnostic e)
  if str r "status" == "finished" then return 0
  let r := envelope r
  if json || op == "session" || args.contains "--detail" then IO.println r.compress else printAnswer op r
  return exitCode (str r "status")

end Theseus.Terminal
