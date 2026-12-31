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
  fuel : Nat := 512
  values : List Int := [0, -1, 1]
  out : Option FilePath := none
  inputs : Inputs := .bounded
  proof : Option FilePath := none

def Options.set (o : Options) (flag value : String) : IO Options := do
  match flag with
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
    return {o with fuel := n}
  | "--values" =>
    let .ok xs := Json.parse value >>= fromJson? (α := List Int)
      | reject "invalid_input" "Use --values '[0,-1,1]'"
    unless !xs.isEmpty && xs.length ≤ 16 && xs.Nodup &&
        xs.all (fun n => -2147483648 ≤ n && n ≤ 2147483647) do
      reject "invalid_input" "Use 1..16 distinct signed 32-bit values"
    return {o with values := xs}
  | _ => reject "invalid_input" s!"Unexpected option {flag}"

private structure Baseline where
  snap : String
  spec : String
  query : Query.Reviewed
  digest : String
  source : Json
  translation : String

/-- Review only the original statement and import. No original proof,
    cached object or helper module is copied to either temporary project. -/
private def baseline (p : Project) (digest : String) (timeout : Nat) : IO Baseline := do
  let snap ← p.snapshot
  let lock ← read (p.dir/"contract.lock.json")
  unless (← sha lock.compress) == digest do
    reject "stale" "Reviewed lock digest does not match"
  unless str (field lock "boundary") "profile" == "semantic" && (field lock "tasks").isNull do
    reject "unsupported" "Expected a locked semantic query without proof tasks"
  unless str lock "tools" == (← p.semanticTools) do
    reject "stale" "Use the same translator and checkers as the reviewed query"
  let selection := field lock "selection"
  unless selection == field (field p.cfg "targets") p.target &&
      field (field lock "build") "entry" == p.entry do
    reject "stale" "The selected declaration or build entry differs from the reviewed one"
  let spec := str lock "spec"
  -- Recompiling arbitrary predicates that mention App.program could
  -- change the promised behavior when the implementation changes.
  let some query := Query.reviewed? spec
    | reject "unsupported" "Expected an unmodified generated query spec"
  let code ← IO.FS.readFile (p.dir/"Imported.lean")
  let source ← read (p.dir/"source.json")
  let translation := str lock "translation"
  let receipt ← sha (without source ["translation"]).compress
  unless (← IO.FS.readFile (p.dir/"Spec.lean")) == spec && (← sha code) == translation &&
      str source "translation" == translation && code.startsWith ("-- Theseus source " ++ receipt ++ "\n") &&
      field lock "build" == field source "build" do
    reject "stale" "Restore the reviewed spec, import and receipt before checking a new body"
  IO.FS.withTempDir fun dir => do
    save (dir/"Imported.lean") code
    save (dir/"Spec.lean") spec
    write (dir/"contract.lock.json") lock
    let b : Build := {rt := p.rt, dir, work := dir, tools := "", cache := none, timeout}
    let review ← b.trust #["--review",dir.toString,digest]
    unless str review "review" == "statement-only" && field review "statement" == field lock "boundary" &&
        str review "lock" == digest && str review "translation" == translation do
      reject "rejected" "Could not replay the original statement"
  return {snap, spec, query, digest, source, translation}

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
private def thresholds (query : Query.Reviewed) : List (Int × Int) :=
  Query.CountWhere.probes (match query.op with
    | .countWhere clauses => clauses
    | .named _ => [])

/-- Describe the exact batches passed to the probe. Explicit search options
    always restrict the run to one batch. -/
private def plan (query : Query.Reviewed) (opts : Options) (total : Nat) : List Json :=
  let samples := query.samples.map fun row => (row.xs, row.key)
  let edges := (thresholds query).map fun (x,k) => ([x],k)
  let examples := obj [("search",js "examples"),("pairs",toJson samples.length),("inputs",toJson samples)]
  let boundaries := obj [("search",js "boundaries"),("pairs",toJson edges.length),("inputs",toJson edges)]
  let bounded := obj [("search",js "bounded"),("pairs",toJson total),("inputs",toJson opts.values),
    ("maxLength",toJson opts.maxLength)]
  match opts.inputs with
  | .automatic => (if samples.isEmpty then [] else [examples]) ++ [boundaries, bounded]
  | .bounded => [bounded]
  | .examples => [examples]
  | .boundaries => [boundaries]

/-- Evaluate the actual locked predicates and argument order. The edited
    implementation need not match the loop shape used to author the query. -/
private def discover (p : Project) (old : Baseline) (positive : Option String)
    (opts : Options) (batches : List Json) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun work => do
  let mut b : Build := {rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout}
  for (name, source) in [("Imported",p.code), ("Spec",old.spec)] do
    let (next, ok) ← b.compile name (some source)
    unless ok do reject "lean_error" s!"Failed to compile {name}" [("diagnostics",field next.messages name)]
    b := next
  let mut attempt := obj []
  if let some script := positive then
    -- A trial can save a full lock and replay on an open proof. Its result
    -- only selects which statement to certify in a second, clean directory.
    let (trial, compiled) ← b.compile "Proof" (some script)
    -- A file with an unrelated theorem can elaborate without proving the
    -- claim. Give the author the audit error and still try to refute it.
    let (trial, ok) ← if compiled && opts.proof.isSome then
        trial.compileAudit ["Imported","Spec","Proof"] []
      else pure (trial, compiled)
    if ok then return obj [("reason",js "prove")]
    let snap ← sha (toJson [old.digest,p.revision,script]).compress
    let messages := rows trial.messages "Proof" ++ rows trial.messages "TerminalAudit"
    let info ← feedback p "Proof" script snap messages false
    attempt := obj [("proofAttempt",info.mergeObj (obj [("script",js script),
      ("phase",js (if compiled then "audit" else "elaboration"))]))]
  save (work/"Probe.lean") probeSource
  let r ← b.run b.rt.lean.toString #["--run","Probe.lean",toString opts.fuel,(toJson batches).compress]
  let .ok report := Json.parse r.stdout
    | reject "lean_error" "Could not run query search" [("log",js (r.stdout ++ r.stderr))]
  unless r.exitCode == 0 do reject "lean_error" "Query search failed"
  return report.mergeObj attempt

/-- Use the same source checks and empty-kernel replay for both outcomes. -/
private def certify (p : Project) (spec proof : String) (timeout : Nat) (dir : FilePath) : IO Json := do
  let target := {p with dir}
  save (dir/"Imported.lean") p.code
  write (dir/"source.json") p.decl
  save (dir/"Spec.lean") spec
  save (dir/"Proof.lean") proof
  let derived ← target.check "lock" true timeout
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

private def refute (p : Project) (old : Baseline) (row : Json) (opts : Options) (timeout : Nat)
    (dir : FilePath) : IO Json := do
  let xs ← IO.ofExcept (row.getObjValAs? (List Int) "xs")
  let key ← IO.ofExcept (row.getObjValAs? Int "key")
  let expected ← IO.ofExcept (row.getObjValAs? Nat "expected")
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
    let [x] := xs | reject "rejected" "Expected a singleton boundary probe"
    unless (thresholds old.query).contains (x,key) do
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
  if observed == (expected : Int) then reject "rejected" "Expected a different return"
  let some negative := QueryBridge.refutation? old.spec old.digest xs key expected observed
    | reject "unsupported" "Expected the generated query claim at the end of Spec.lean"
  let certificate ← certify p negative (Refutation.proof opts.fuel) timeout dir
  let witness := obj [("xs", toJson xs), ("key", toJson key), ("expected", toJson expected),
    ("observed", toJson observed)]
  return certificate.mergeObj (status "refuted" [("witness",witness),
    ("regression_cpp",js (old.query.regression xs key expected)),
    ("message",js s!"On {xs} with key {key}, the model returned {observed}. Expected {expected}.")])

private def inconclusive (reason : String) (data : List (String × Json) := []) : Json :=
  status "inconclusive" ([("reason",js reason),
    ("message",js s!"{reason}. No verified counterexample. This does not establish correctness.")] ++ data)

private def requireNew (dir : FilePath) : IO Unit := do
  if ← dir.pathExists then reject "invalid_input" s!"Choose a new --out directory. {dir} already exists."

/-- Publish only the independently checked files. A partial copy has no lock. -/
private def publish (src dst : FilePath) : IO String := do
  requireNew dst
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.createDir dst
  for name in ["Imported.lean","source.json","Spec.lean","Proof.lean","contract.lock.json"] do
    let data ← IO.FS.readBinFile (src/name)
    IO.FS.withFile (dst/name) .writeNew fun h => h.write data
  return (← IO.FS.realPath dst).toString

private def search (p : Project) (digest : String) (mode : Mode) (opts : Options) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun dir => do
  if let some dst := opts.out then requireNew dst
  let total := (List.range (opts.maxLength+1)).foldl (fun n i => n + opts.values.length^(i+1)) 0
  if (opts.inputs == .bounded || opts.inputs == .automatic) && total > 10000 then
    reject "invalid_input" "Reduce --values or --max-length to at most 10000 input pairs"
  let old ← baseline p digest timeout
  if opts.inputs == .examples && old.query.samples.isEmpty then
    reject "invalid_input" "This reviewed spec has no examples. Omit --from-examples."
  -- A separate proposal is opt-in. Never pick up an unfinished working proof
  -- implicitly. Retain the same bytes for both trial and independent replay.
  let positive ← match mode, opts.proof with
    | .find, none => pure none
    | .find, some _ => reject "invalid_input" "Use check-change --proof FILE"
    | .checkChange, none => pure (some old.query.proof)
    | .checkChange, some file => do
      unless ← file.pathExists do reject "missing_input" s!"Missing proof proposal {file}"
      if ← file.isDir then reject "invalid_input" "Supply a Lean file as --proof FILE"
      pure (some (← IO.FS.readFile file))
  let (live, _) ← p.reselect
  let settings := fun source => without (field source "build") ["dependencies","preprocessedHash"]
  unless settings old.source == settings live.decl do
    reject "stale" "Build settings changed since the query was reviewed"
  let inputKey := if mode == .find then "lock" else "reviewedLock"
  let batches := plan old.query opts total
  let bounds := match batches with
    | [one] => pairs (without one ["inputs"])
    | _ => [("search",js "auto"), ("pairs",toJson ((batches.map (num · "pairs")).sum)),
        ("maxLength",toJson opts.maxLength)]
  let bounds := if opts.inputs == .bounded || opts.inputs == .automatic then
      ("values",toJson opts.values) :: bounds else bounds
  let proposal ← match positive with
    | some script => pure [("proofSource",js (if opts.proof.isSome then "file" else "generated")),
                           ("proofHash",js (← sha script))]
    | none => pure []
  let context := live.summary.mergeObj (obj ([(inputKey,js digest), ("originalTranslation",js old.translation),
    ("operatorChanges",.arr (changes old.source live.decl)), ("fuel",toJson opts.fuel)] ++ bounds ++ proposal))
  let answer ← try
    let report ← discover live old positive opts batches timeout
    if str report "reason" == "prove" then
      let some script := positive | reject "rejected" "Unexpected proof result during search"
      let certificate ← certify live old.spec script timeout dir
      pure (certificate.mergeObj (status "verified" [
        ("message",js "The current translation satisfies the reviewed query. Independent replay passed.")]))
    else
      let mut result ← if str report "reason" == "candidate" then refute live old report opts timeout dir
        else pure (inconclusive (str report "reason"))
      if mode == .find && str result "status" == "refuted" then
        result := (without result ["lock","boundary"]).mergeObj
          (status "counterexample" [("refutationLock",field result "lock")])
      let details := (pairs report).filter fun (k,_) => ["tested","excluded","proofAttempt","origin","phases"].contains k
      pure (result.mergeObj (obj details))
  catch e =>
    let error := diagnostic e
    if str error "status" == "stale" then throw e
    pure (inconclusive (str error "status") [("failure",error)])
  if let some file := opts.proof then
    unless (← file.pathExists) && some (← IO.FS.readFile file) == positive do
      reject "stale" "Proof proposal changed during verification"
  unless (← p.snapshot) == old.snap && (← read configFile) == p.cfg &&
      (← Database.evidence p.entry) == field live.decl "build" do
    reject "stale" "Project or source changed during counterexample search"
  let report := context.mergeObj answer
  if let some dst := opts.out then
    if ["verified","refuted","counterexample"].contains (str report "status") then
      return report.setObjVal! "directory" (js (← publish dir dst))
  return report

def run (p : Project) (digest : String) (mode : Mode) (opts : Options) (timeout : Nat) : IO Json := do
  try search p digest mode opts timeout
  catch e =>
    let error := diagnostic e
    unless str error "status" == "budget_exhausted" do throw e
    return inconclusive "budget_exhausted" [("failure",error)]

end Theseus.Terminal.Counterexample
