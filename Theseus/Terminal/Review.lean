import Theseus.Terminal.Build
import Theseus.Terminal.Query

/-! Replay the approved statement from the archived import alone. The
    original build tree and any author proof are deliberately unused. -/
namespace Theseus.Terminal
open Lean System

/-- Bind the translator and checkers independently of paths and proof libraries. -/
def Runtime.semanticTools (rt : Runtime) : IO String := do
  sha (toJson (← (← rt.checkers).mapM objectHash)).compress

namespace Query

structure Archive where
  lock : Json
  imported : String
  selection : Json
  spec : String
  query : Query.Reviewed
  digest : String
  source : Json
  translation : String

private def format := "theseus.query/v1"

private def readQuery (folder : FilePath) : IO (Json × Json × String × String) := do
  unless ← folder.isDir do
    let data ← read folder
    unless str data "format" == format && (pairs data).length == 4 &&
        (field data "lock").getObj?.isOk && (field data "source").getObj?.isOk &&
        (field data "imported").getStr?.isOk do
      reject "invalid_input" "Expected a theseus.query/v1 file or a reviewed query directory"
    let lock := field data "lock"
    return (lock, field data "source", str data "imported", str lock "spec")
  for name in ["contract.lock.json","Imported.lean","Spec.lean","source.json"] do
    unless ← (folder/name).pathExists do reject "missing_input" s!"Missing reviewed file {folder/name}"
  return (← read (folder/"contract.lock.json"), ← read (folder/"source.json"),
          ← IO.FS.readFile (folder/"Imported.lean"), ← IO.FS.readFile (folder/"Spec.lean"))

private def checkedInputs (rt : Runtime) (path : FilePath) (digest label : String) :
    IO (Json × Json × String × String) := do
  let (lock, source, code, suppliedSpec) ← readQuery path
  unless (← sha lock.compress) == digest do
    reject "stale" s!"{label} lock digest does not match"
  unless str (field lock "boundary") "profile" == "semantic" && (field lock "tasks").isNull do
    reject "unsupported" "Expected a locked semantic query without proof tasks"
  unless str lock "tools" == (← rt.semanticTools) do
    reject "stale" "Use the same translator and checkers as the reviewed query"
  let selection := field lock "selection"
  let spec := str lock "spec"
  let translation := str lock "translation"
  let receipt ← sha (without source ["translation"]).compress
  unless suppliedSpec == spec && (← sha code) == translation &&
      str source "translation" == translation && code.startsWith ("-- Theseus source " ++ receipt ++ "\n") &&
      field lock "build" == field source "build" &&
      ["signature","key","result","file"].all (fun k => field selection k == field source k) do
    reject "stale" s!"{label} spec, import or receipt differs from its lock"
  return (lock, source, code, spec)

-- The checker only sees the captured sources. Ignore neighboring Lean
-- modules, object files, build databases and previous verification reports.
private def replaySources (rt : Runtime) (lock : Json) (code spec digest : String)
    (timeout : Nat) (proof : Option String := none) : IO Json :=
  IO.FS.withTempDir fun dir => do
    save (dir/"Imported.lean") code
    save (dir/"Spec.lean") spec
    write (dir/"contract.lock.json") lock
    let b : Build := {rt, dir, work := dir, tools := "", cache := none, timeout}
    let args ← match proof with
      | none => pure #["--review",dir.toString,digest]
      | some text => do
        save (dir/"Proof.lean") text
        pure #[dir.toString,digest]
    let report ← b.trust args
    let ok := if proof.isSome then str report "replay" == "empty-kernel"
      else str report "review" == "statement-only"
    unless ok && field report "statement" == field lock "boundary" &&
        str report "lock" == digest && field report "translation" == field lock "translation" do
      reject "rejected" "Independent replay did not confirm the archived statement"
    return report

/-- Review only the original statement and import. No original proof,
    cached object or helper module is copied to the temporary checker. -/
def review (rt : Runtime) (path : FilePath) (digest : String) (timeout : Nat) : IO Archive := do
  let (lock, source, code, spec) ← checkedInputs rt path digest "Reviewed"
  -- Recompiling arbitrary predicates that mention App.program could
  -- change the promised behavior when the implementation changes.
  let some query := Query.reviewed? spec
    | reject "unsupported" "Expected an unmodified generated query spec"
  let selection := field lock "selection"
  let translation := str lock "translation"
  discard <| replaySources rt lock code spec digest timeout
  return {lock, imported := code, selection, spec, query, digest, source, translation}

def Archive.checkCurrent (old : Archive) (path : FilePath) : IO Unit := do
  let (lock, source, code, spec) ← try readQuery path catch _ =>
    reject "stale" "The reviewed query is no longer available"
  unless lock == old.lock && source == old.source && code == old.imported && spec == old.spec do
    reject "stale" "The reviewed query changed during verification"

/-- Verify what the bundle actually proves against a separately approved
    requirement. This makes no assertion about any current C++ checkout. -/
def replayQuery (rt : Runtime) (path : FilePath) (digest : String)
    (bundle : FilePath) (approved : String) (timeout : Nat) : IO Json := do
  unless (← bundle.isDir) && (← (bundle/"Proof.lean").pathExists) do
    reject "missing_input" "Expected a query evidence directory containing Proof.lean"
  let contents ← checkedInputs rt bundle approved "Bundle"
  let (lock, source, code, spec) := contents
  let proof ← IO.FS.readFile (bundle/"Proof.lean")
  let old ← review rt path digest timeout
  let outcome ← if spec == old.spec then
      pure <| status "verified" [("message",js "The archived model satisfies the reviewed query.")]
    else do
      let some (xs, key, expected, observed) := QueryBridge.witness? old.spec digest spec
          old.query.op.signed old.query.op.arithmetic? old.query.op.sumWhere? old.query.op.flag?
          old.query.op.indexWhere? old.query.keyed
        | reject "rejected" "The bundle proves neither this reviewed statement nor its generated refutation"
      let witness := obj [("xs",toJson xs), ("key",toJson key), ("expected",toJson expected),
        ("observed",toJson observed)]
      pure <| status "refuted" [("witness",witness),
        ("regression_cpp",js (old.query.regression xs key expected)),
        ("message",js s!"On {xs} with key {key}, the archived model returned {observed}. Expected {expected}.")]
  let trust ← replaySources rt lock code spec approved timeout proof
  old.checkCurrent path
  let unchanged ← try
    pure ((← readQuery bundle) == contents && (← IO.FS.readFile (bundle/"Proof.lean")) == proof)
  catch _ => pure false
  unless unchanged do reject "stale" "The proof bundle changed during replay"
  return outcome.mergeObj (obj [("scope",js "archived-model"), ("reviewedLock",js digest),
    ("originalTranslation",js old.translation), ("originalSelection",old.selection),
    ("lock",js approved), ("translation",field lock "translation"), ("signature",field source "signature"),
    ("boundary",field lock "boundary"), ("trust",trust)])

/-- Serialize the exact data that passed statement review. Never read an
    author proof or open a second copy of a potentially changed input. -/
def Archive.pack (old : Archive) (dst : FilePath) : IO Json := do
  if ← dst.pathExists then reject "conflict" s!"Choose a new file. {dst} already exists."
  let contents := obj [("format",js format),("lock",old.lock),("source",old.source),("imported",js old.imported)]
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.withFile dst .writeNew fun h => h.putStrLn contents.compress
  let path ← IO.FS.realPath dst
  return status "packed" [("path",js path.toString),("reviewedLock",js old.digest),
    ("review",js "statement-only"),("originalTranslation",js old.translation),
    ("message",js s!"Saved the reviewed query in {path}. Keep the approved digest separately.")]

end Query
end Theseus.Terminal
