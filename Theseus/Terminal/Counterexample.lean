import Theseus.Terminal.Feedback
import Theseus.Terminal.Refutation

/-! Search the changed translation against a reviewed query. Only an
    independent proof of its negation can turn a candidate into a finding. -/
namespace Theseus.Terminal.Counterexample
open Lean System

structure Options where
  maxLength : Nat := 4
  fuel : Nat := 512
  values : List Int := [0, -1, 1]
  out : Option FilePath := none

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
  unless Query.generatedSpec spec do
    reject "unsupported" "Expected an unmodified generated query spec"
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
  return {snap, spec, digest, source, translation}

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

/-- Evaluate the actual locked predicates and argument order. The edited
    implementation need not match the loop shape used to author the query. -/
private def discover (p : Project) (spec : String) (opts : Options) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun work => do
  let mut b : Build := {rt := p.rt, dir := p.dir, work, tools := "", cache := none, timeout}
  for (name, source) in [("Imported",p.code), ("Spec",spec)] do
    let (next, ok) ← b.compile name (some source)
    unless ok do reject "lean_error" s!"Failed to compile {name}" [("diagnostics",field next.messages name)]
    b := next
  save (work/"Probe.lean") probeSource
  let r ← b.run b.rt.lean.toString #["--run","Probe.lean",toString opts.maxLength,
    toString opts.fuel,(toJson opts.values).compress]
  let .ok report := Json.parse r.stdout
    | reject "lean_error" "Could not run query search" [("log",js (r.stdout ++ r.stderr))]
  unless r.exitCode == 0 do reject "lean_error" "Query search failed"
  return report

private def certify (p : Project) (old : Baseline) (row : Json) (opts : Options) (timeout : Nat)
    (dir : FilePath) : IO Json := do
  let xs ← IO.ofExcept (row.getObjValAs? (List Int) "xs")
  let key ← IO.ofExcept (row.getObjValAs? Int "key")
  let expected ← IO.ofExcept (row.getObjValAs? Nat "expected")
  let observed ← IO.ofExcept (row.getObjValAs? Int "observed")
  unless xs.length ≤ opts.maxLength && (key :: xs).all opts.values.contains && observed != (expected : Int) do
    reject "rejected" "Invalid candidate from search"
  let some negative := QueryBridge.refutation? old.spec old.digest xs key expected observed
    | reject "unsupported" "Expected the generated query claim at the end of Spec.lean"
  let proof := Refutation.proof opts.fuel
  let target := {p with dir}
  save (dir/"Imported.lean") p.code
  write (dir/"source.json") p.decl
  save (dir/"Spec.lean") negative
  save (dir/"Proof.lean") proof
  let derived ← target.check "lock" true timeout
  unless str derived "status" == "locked" && str (field derived "boundary") "profile" == "semantic" do
    reject "rejected" "Cannot bind the refutation to a semantic statement" [("diagnostics",field derived "diagnostics")]
  let digest := str derived "lock"
  let checked ← target.check "trust" true timeout (expectedLock := some digest)
  let trust := field checked "trust"
  unless str checked "status" == "verified" && str checked "lock" == digest &&
      str trust "replay" == "empty-kernel" && str trust "translation" == p.revision do
    reject "rejected" "The negation proof did not pass independent replay" [("diagnostics",field checked "diagnostics")]
  let witness := obj [("xs", toJson xs), ("key", toJson key), ("expected", toJson expected),
    ("observed", toJson observed)]
  return status "counterexample" [("witness",witness), ("refutationLock",js digest),
    ("trust",trust), ("theorem",field checked "theorem"), ("proof",js proof),
    ("message",js s!"On {xs} with key {key}, the model returned {observed}. Expected {expected}.")]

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

private def search (p : Project) (digest : String) (opts : Options) (timeout : Nat) : IO Json :=
    IO.FS.withTempDir fun dir => do
  if let some dst := opts.out then requireNew dst
  let total := (List.range (opts.maxLength+1)).foldl (fun n i => n + opts.values.length^(i+1)) 0
  if total > 10000 then reject "invalid_input" "Reduce --values or --max-length to at most 10000 input pairs"
  let old ← baseline p digest timeout
  let (live, _) ← p.reselect
  let settings := fun source => without (field source "build") ["dependencies","preprocessedHash"]
  unless settings old.source == settings live.decl do
    reject "stale" "Build settings changed since the query was reviewed"
  let context := live.summary.mergeObj (obj [("lock",js digest), ("originalTranslation",js old.translation),
    ("operatorChanges",.arr (changes old.source live.decl)), ("values",toJson opts.values),
    ("maxLength",toJson opts.maxLength), ("fuel",toJson opts.fuel), ("pairs",toJson total)])
  let answer ← try
    let report ← discover live old.spec opts timeout
    let result ← if str report "reason" == "candidate" then certify live old report opts timeout dir
      else pure (inconclusive (str report "reason"))
    pure (result.mergeObj (obj [("tested",field report "tested"),("excluded",field report "excluded")]))
  catch e =>
    let error := diagnostic e
    if str error "status" == "stale" then throw e
    pure (inconclusive (str error "status") [("failure",error)])
  unless (← p.snapshot) == old.snap && (← read configFile) == p.cfg &&
      (← Database.evidence p.entry) == field live.decl "build" do
    reject "stale" "Project or source changed during counterexample search"
  let report := context.mergeObj answer
  if let some dst := opts.out then
    if str report "status" == "counterexample" then
      return report.setObjVal! "directory" (js (← publish dir dst))
  return report

def run (p : Project) (digest : String) (opts : Options) (timeout : Nat) : IO Json := do
  try search p digest opts timeout
  catch e =>
    let error := diagnostic e
    unless str error "status" == "budget_exhausted" do throw e
    return inconclusive "budget_exhausted" [("failure",error)]

end Theseus.Terminal.Counterexample
