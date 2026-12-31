import Theseus.Terminal.Feedback
import Theseus.Terminal.Refutation

/-! Search the changed translation against a reviewed query. Only an
    independent proof of its negation can turn a candidate into a finding. -/
namespace Theseus.Terminal.Counterexample
open Lean System

inductive Mode where
  | find
  | checkChange
  deriving BEq

inductive Inputs where
  | automatic
  | bounded
  | examples
  | boundaries
  deriving BEq

structure Options where
  maxLength : Nat := 4
  fuel : Option Nat := none
  values : List Int := [0, -1, 1]
  out : Option FilePath := none
  inputs : Inputs := .bounded
  proof : Option FilePath := none
  proofs : List FilePath := []

/-- The five-element window-position probe takes more than 512 model
    steps. Keep discovery and replay on the same explicit call budget. -/
def Options.fuelFor (o : Options) (op : Query.Operation) : Nat :=
  o.fuel.getD (if op.window?.any Query.WindowMode.indexed then 1024 else 512)

def Options.set (o : Options) (flag value : String) : IO Options := do
  match flag with
  | "--proofs" =>
    let .ok paths := Json.parse value >>= fromJson? (α := List String)
      | reject "invalid_input" "Use --proofs with a JSON array of file paths"
    unless !paths.isEmpty && paths.length ≤ 8 && paths.Nodup &&
        paths.all (fun s => !s.trimAscii.isEmpty && !s.contains '\x00') do
      reject "invalid_input" "Supply one to eight distinct proof file paths"
    return {o with proofs := paths.map FilePath.mk}
  | "--out" =>
    if value.isEmpty || value.startsWith "--" then reject "invalid_input" "Use --out NEW_DIRECTORY"
    return {o with out := some value}
  | "--max-length" =>
    let some n := value.toNat? | reject "invalid_input" "Use --max-length 0..8"
    unless n ≤ 8 do reject "invalid_input" "Use --max-length 0..8"
    return {o with maxLength := n}
  | "--fuel" =>
    let some n := value.toNat? | reject "invalid_input" "Use --fuel 1..2048"
    unless 0 < n && n ≤ 2048 do reject "invalid_input" "Use --fuel 1..2048"
    return {o with fuel := some n}
  | "--values" =>
    let .ok xs := Json.parse value >>= fromJson? (α := List Int)
      | reject "invalid_input" "Use --values '[0,-1,1]'"
    unless !xs.isEmpty && xs.length ≤ 16 && xs.Nodup &&
        xs.all (fun n => -2147483648 ≤ n && n ≤ 2147483647) do
      reject "invalid_input" "Use 1..16 distinct signed 32-bit values"
    return {o with values := xs}
  | _ => reject "invalid_input" s!"Unexpected option {flag}"

private def changes (before after : Json) : Array Json := Id.run do
  let mut prior : Std.HashMap (String × String) Json := {}
  for p in rows before "occurrences" do
    if !(str p "opcode").isEmpty then prior := prior.insert (str p "key", str p "path") p
  let mut out := #[]
  for p in rows after "occurrences" do
    let some old := prior[(str p "key", str p "path")]? | continue
    if str old "kind" == str p "kind" && !(str p "opcode").isEmpty && str old "opcode" != str p "opcode" then
      out := out.push (obj [("file",field p "file"), ("line",field p "line"), ("column",field p "column"),
        ("before",field old "expression"), ("after",field p "expression")])
  return out

private def probeSource := include_str "Probe.lean.in"

/-- The reviewed operation supplies the thresholds, never the edited body.
    Named queries compare against the key with no additional literals. -/
private def thresholds (query : Query.Reviewed) : List (List Int × Int) :=
  let singles := (Query.CountWhere.probes query.op.clauses).map fun (x,k) => ([x],k)
  singles ++ query.op.orderProbes

/-- Describe the exact batches passed to the probe. Explicit search options
    always restrict the run to one batch. -/
private def plan (query : Query.Reviewed) (opts : Options) (total : Nat) : List Json :=
  let samples := query.samples.map fun row => (row.xs, row.key)
  let edges := thresholds query
  let examples := obj [("search",js "examples"),("pairs",toJson samples.length),("inputs",toJson samples)]
  let boundaries := obj [("search",js "boundaries"),("pairs",toJson edges.length),("inputs",toJson edges)]
  let bounded := obj [("search",js "bounded"),("pairs",toJson total),("inputs",toJson opts.values),
    ("maxLength",toJson opts.maxLength)]
  match opts.inputs with
  | .automatic => (if samples.isEmpty then [] else [examples]) ++ [boundaries, bounded]
  | .bounded => [bounded]
  | .examples => [examples]
  | .boundaries => [boundaries]

private structure Proposal where
  file : Option FilePath
  script : String
  hash : String

private def proposals (mode : Mode) (opts : Options) (old : Query.Archive) : IO (List Proposal) := do
  let paths := opts.proof.toList ++ opts.proofs
  if mode == .find then
    unless paths.isEmpty do reject "invalid_input" "Use check-change or check-query to try a proof"
    return []
  if paths.isEmpty then return [⟨none,old.query.proof,← sha old.query.proof⟩]
  paths.mapM fun path => do
    unless ← path.pathExists do reject "missing_input" s!"Missing proof proposal {path}"
    if ← path.isDir then reject "invalid_input" "Supply a Lean file for each proof"
    let script ← IO.FS.readFile path
    return ⟨some path,script,← sha script⟩

/-- Start each trial in a private module directory. Reuse only the fresh
    import and statement, never another candidate's objects or messages. -/
private def tryProof (p : Project) (old : Query.Archive) (base : Build) (item : Proposal)
    (index : Nat) : IO (Bool × Json) := do
  let start ← IO.monoMsNow
  let (ok, info) ← try
    IO.FS.withTempDir fun work => do
      for name in ["Imported.lean","Imported.olean","Spec.lean","Spec.olean"] do
        IO.FS.writeBinFile (work/name) (← IO.FS.readBinFile (base.work/name))
      let b := {base with work}
      let (trial, compiled) ← b.compile "Proof" (some item.script)
      let (trial, ok) ← if compiled && item.file.isSome then
          trial.compileAudit ["Imported","Spec","Proof"] []
        else pure (trial, compiled)
      let snap ← sha (toJson [old.digest,p.revision,item.script]).compress
      let messages := rows trial.messages "Proof" ++ rows trial.messages "TerminalAudit"
      let info ← feedback p "Proof" item.script snap messages ok
      return (ok, info.setObjVal! "phase" (js (if compiled then "audit" else "elaboration")))
  catch e =>
    let error := diagnostic e
    unless str error "status" == "budget_exhausted" do throw e
    pure (false, error.mergeObj (obj [("phase",js "timeout"),("diagnostics",.arr #[error])]))
  return (ok, info.mergeObj (obj [("index",toJson index), ("file",toJson (item.file.map (·.toString))),
    ("proofHash",js item.hash), ("script",js item.script), ("elapsedMs",toJson ((← IO.monoMsNow)-start))]))

def inconclusive (reason : String) (data : List (String × Json) := []) : Json :=
  status "inconclusive" ([("reason",js reason),
    ("message",js s!"{reason}. No verified counterexample. This does not establish correctness.")] ++ data)

def unconfirmed (e : IO.Error) : IO Json := do
  let error := diagnostic e
  if str error "status" == "stale" then throw e
  return inconclusive (str error "status") [("failure",error)]

/-- Evaluate the actual locked predicates and argument order. The edited
    implementation need not match the loop shape used to author the query. -/
private def discover (p : Project) (old : Query.Archive) (items : List Proposal)
    (opts : Options) (batches : List Json) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun work => do
  let mut b : Build := {rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout}
  for (name, source) in [("Imported",p.code), ("Spec",old.spec)] do
    let (next, ok) ← b.compile name (some source)
    unless ok do reject "lean_error" s!"Failed to compile {name}" [("diagnostics",field next.messages name)]
    b := next
  let mut attempts := #[]
  let mut selected := none
  for (item,index) in items.zipIdx do
    let (ok, info) ← tryProof p old b item index
    attempts := attempts.push info
    if ok && selected.isNone then selected := some index
  let attempt := if !opts.proofs.isEmpty then obj [("proofAttempts",.arr attempts)]
    else if selected.isSome then obj []
    else if let some failed := attempts.back? then obj [("proofAttempt",failed)] else obj []
  if let some index := selected then
    return attempt.mergeObj (obj [("reason",js "prove"),("selectedProof",toJson index)])
  -- Preserve the trial diagnostics even when evaluation runs out of time.
  try
    save (work/"Probe.lean") probeSource
    let r ← b.run b.rt.lean.toString #["--run","Probe.lean",toString (opts.fuelFor old.query.op),(toJson batches).compress]
    let .ok report := Json.parse r.stdout
      | reject "lean_error" "Could not run query search" [("log",js (r.stdout ++ r.stderr))]
    unless r.exitCode == 0 do reject "lean_error" "Query search failed"
    return report.mergeObj attempt
  catch e => return (← unconfirmed e).mergeObj attempt

/-- Lock a separate evidence bundle without writing into the author's project. -/
def lockEvidence (p : Project) (spec proof : String) (timeout : Nat) (dir : FilePath) : IO Json := do
  let target := {p with dir}
  save (dir/"Imported.lean") p.code
  write (dir/"source.json") p.decl
  save (dir/"Spec.lean") spec
  save (dir/"Proof.lean") proof
  target.check "lock" true timeout

/-- Use the same source checks and empty-kernel replay for both outcomes. -/
private def certify (p : Project) (spec proof : String) (timeout : Nat) (dir : FilePath) : IO Json := do
  let target := {p with dir}
  let derived ← lockEvidence p spec proof timeout dir
  unless str derived "status" == "locked" && str (field derived "boundary") "profile" == "semantic" do
    reject "rejected" "Expected a semantic statement" [("diagnostics",field derived "diagnostics")]
  let digest := str derived "lock"
  let checked ← target.check "trust" true timeout (expectedLock := some digest)
  let trust := field checked "trust"
  unless str checked "status" == "verified" && str checked "lock" == digest &&
      str trust "replay" == "empty-kernel" && str trust "translation" == p.revision do
    reject "rejected" "Independent replay failed" [("diagnostics",field checked "diagnostics")]
  return obj [("lock",js digest), ("boundary",field checked "boundary"), ("trust",trust),
    ("theorem",field checked "theorem"), ("proof",js proof)]

private def refute (p : Project) (old : Query.Archive) (row : Json) (opts : Options) (timeout : Nat)
    (dir : FilePath) : IO Json := do
  let xs ← IO.ofExcept (row.getObjValAs? (List Int) "xs")
  let key ← IO.ofExcept (row.getObjValAs? Int "key")
  let expected ← IO.ofExcept (row.getObjValAs? Int "expected")
  let observed ← IO.ofExcept (row.getObjValAs? Int "observed")
  let inputs ← if opts.inputs == .automatic then do
      let some phase := (rows row "phases").back? | reject "rejected" "Missing candidate phase"
      match str phase "search" with
      | "examples" => pure Inputs.examples
      | "boundaries" => pure Inputs.boundaries
      | "bounded" => pure Inputs.bounded
      | _ => reject "rejected" "Unexpected candidate phase"
    else pure opts.inputs
  if inputs == .boundaries then
    unless (thresholds old.query).contains (xs,key) do
      reject "rejected" "Candidate outside the reviewed comparison boundaries"
  else if inputs == .examples then
    let origin := field row "origin"
    let index ← IO.ofExcept (origin.getObjValAs? Nat "sample")
    let some sample := old.query.samples[index]? | reject "rejected" "Unknown reviewed example"
    unless sample.expected.isSome && sample.key == key && xs.isSublist sample.xs &&
        field origin "key" == toJson key && field origin "xs" == toJson sample.xs do
      reject "rejected" "Candidate does not come from the reviewed example"
  else
    unless xs.length ≤ opts.maxLength && (key :: xs).all opts.values.contains do
      reject "rejected" "Candidate outside search bounds"
  if observed == expected then reject "rejected" "Expected a different return"
  let some negative := QueryBridge.refutation? old.spec old.digest xs key expected observed
      old.query.op.signed old.query.op.arithmetic? old.query.op.sumWhere? old.query.op.flag?
      old.query.op.indexWhere? old.query.keyed old.query.op.unseeded? old.query.op.subarray?
      old.query.op.excursion? old.query.op.window? old.query.op.distance? old.query.op.crossing?
    | reject "unsupported" "Expected the generated query claim at the end of Spec.lean"
  let certificate ← certify p negative (Refutation.proof (opts.fuelFor old.query.op) old.query.keyed) timeout dir
  return certificate.mergeObj (old.query.refuted xs key expected observed)

def requireNew (dir : FilePath) : IO Unit := do
  if ← dir.pathExists then reject "invalid_input" s!"Choose a new --out directory. {dir} already exists."

/-- Publish only the independently checked files. A partial copy has no lock. -/
def publish (src dst : FilePath) : IO String := do
  requireNew dst
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.createDir dst
  for name in ["Imported.lean","source.json","Spec.lean","Proof.lean","contract.lock.json"] do
    let data ← IO.FS.readBinFile (src/name)
    IO.FS.withFile (dst/name) .writeNew fun h => h.write data
  return (← IO.FS.realPath dst).toString

private def evaluate (live : Project) (old : Query.Archive) (snap : String) (mode : Mode)
    (opts : Options) (timeout : Nat) (archive : Option FilePath := none) : IO Json :=
    IO.FS.withTempDir fun dir => do
  if let some dst := opts.out then requireNew dst
  let total := (List.range (opts.maxLength+1)).foldl (fun n i => n + opts.values.length^(i+1)) 0
  if (opts.inputs == .bounded || opts.inputs == .automatic) && total > 10000 then
    reject "invalid_input" "Reduce --values or --max-length to at most 10000 input pairs"
  if opts.inputs == .examples && old.query.samples.isEmpty then
    reject "invalid_input" "This reviewed spec has no examples. Omit --from-examples."
  -- A separate proposal is opt-in. Never pick up an unfinished working proof
  -- implicitly. Retain the same bytes for both trial and independent replay.
  let items ← proposals mode opts old
  let inputKey := if mode == .find then "lock" else "reviewedLock"
  let batches := plan old.query opts total
  let bounds := match batches with
    | [one] => pairs (without one ["inputs"])
    | _ => [("search",js "auto"), ("pairs",toJson ((batches.map (num · "pairs")).sum)),
        ("maxLength",toJson opts.maxLength)]
  let bounds := if opts.inputs == .bounded || opts.inputs == .automatic then
      ("values",toJson opts.values) :: bounds else bounds
  let proposal := if opts.proofs.isEmpty then
      items.flatMap fun item => [("proofSource",js (if item.file.isSome then "file" else "generated")),
        ("proofHash",js item.hash)]
    else []
  let comparison := if archive.isSome then
      [("originalSelection",old.selection),("selectionMode",js "local")]
    else [("operatorChanges",.arr (changes old.source live.decl))]
  let context := live.summary.mergeObj (obj ([(inputKey,js old.digest), ("originalTranslation",js old.translation),
    ("fuel",toJson (opts.fuelFor old.query.op))] ++ comparison ++ bounds ++ proposal))
  let report ← try discover live old items opts batches timeout
    catch e => unconfirmed e
  let details := (pairs report).filter fun (k,_) =>
    ["tested","excluded","proofAttempt","proofAttempts","origin","phases"].contains k
  let answer ← try
    if str report "status" == "inconclusive" then pure report
    else if str report "reason" == "prove" then
      let index ← IO.ofExcept (report.getObjValAs? Nat "selectedProof")
      let some item := items[index]? | reject "rejected" "Unexpected proof result during search"
      let certificate ← certify live old.spec item.script timeout dir
      let selection := if opts.proofs.isEmpty then [] else
        [("selectedProof",toJson index), ("proofSource",js "file"), ("proofHash",js item.hash)]
      pure (certificate.mergeObj (status "verified" (selection ++ [
        ("message",js "The current translation satisfies the reviewed query. Independent replay passed.")])))
    else
      let mut result ← if str report "reason" == "candidate" then refute live old report opts timeout dir
        else pure (inconclusive (str report "reason"))
      if mode == .find && str result "status" == "refuted" then
        result := (without result ["lock","boundary"]).mergeObj
          (status "counterexample" [("refutationLock",field result "lock")])
      pure result
  catch e => unconfirmed e
  for item in items do
    if let some file := item.file then
      unless (← file.pathExists) && (← IO.FS.readFile file) == item.script do
        reject "stale" s!"Proof proposal {file} changed during verification"
  if let some path := archive then old.checkCurrent path
  unless (← live.snapshot) == snap && live.sameConfig (← read live.configPath) &&
      (← Database.evidence live.entry) == field live.decl "build" do
    reject "stale" "Project or source changed during counterexample search"
  let report := (context.mergeObj answer).mergeObj (obj details)
  if let some dst := opts.out then
    if ["verified","refuted","counterexample"].contains (str report "status") then
      return report.setObjVal! "directory" (js (← publish dir dst))
  return report

def withinBudget (action : IO Json) : IO Json := do
  try action
  catch e =>
    let error := diagnostic e
    unless str error "status" == "budget_exhausted" do throw e
    return inconclusive "budget_exhausted" [("failure",error)]

def run (p : Project) (digest : String) (mode : Mode) (opts : Options) (timeout : Nat) : IO Json :=
    withinBudget do
  let snap ← p.snapshot
  let old ← p.reviewedQuery digest timeout
  let (live, _) ← p.reselect
  let settings := fun source => without (field source "build") ["dependencies","preprocessedHash"]
  unless settings old.source == settings live.decl do
    reject "stale" "Build settings changed since the query was reviewed"
  evaluate live old snap mode opts timeout

/-- Reuse the statement on an explicitly selected local implementation.
    This does not assert continuity of the original build or source. -/
def checkQuery (rt : Runtime) (archive : FilePath) (digest query : String) (path unit : Option String)
    (index : Option Nat) (opts : Options) (timeout : Nat) : IO Json :=
    withinBudget <| IO.FS.withTempDir fun work => do
  let old ← Query.review rt archive digest timeout
  let live ← Project.forQuery rt work old query path unit index
  evaluate live old (← live.snapshot) .checkChange opts timeout archive

end Theseus.Terminal.Counterexample
