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

/-- Review only the original statement and import. No original proof,
    cached object or helper module is copied to the temporary checker. -/
def review (rt : Runtime) (path : FilePath) (digest : String) (timeout : Nat) : IO Archive := do
  let (lock, source, code, suppliedSpec) ← readQuery path
  unless (← sha lock.compress) == digest do
    reject "stale" "Reviewed lock digest does not match"
  unless str (field lock "boundary") "profile" == "semantic" && (field lock "tasks").isNull do
    reject "unsupported" "Expected a locked semantic query without proof tasks"
  unless str lock "tools" == (← rt.semanticTools) do
    reject "stale" "Use the same translator and checkers as the reviewed query"
  let selection := field lock "selection"
  let spec := str lock "spec"
  -- Recompiling arbitrary predicates that mention App.program could
  -- change the promised behavior when the implementation changes.
  let some query := Query.reviewed? spec
    | reject "unsupported" "Expected an unmodified generated query spec"
  let translation := str lock "translation"
  let receipt ← sha (without source ["translation"]).compress
  unless suppliedSpec == spec && (← sha code) == translation &&
      str source "translation" == translation && code.startsWith ("-- Theseus source " ++ receipt ++ "\n") &&
      field lock "build" == field source "build" do
    reject "stale" "Restore the reviewed spec, import and receipt before checking a new body"
  IO.FS.withTempDir fun dir => do
    save (dir/"Imported.lean") code
    save (dir/"Spec.lean") spec
    write (dir/"contract.lock.json") lock
    let b : Build := {rt, dir, work := dir, tools := "", cache := none, timeout}
    let review ← b.trust #["--review",dir.toString,digest]
    unless str review "review" == "statement-only" && field review "statement" == field lock "boundary" &&
        str review "lock" == digest && str review "translation" == translation do
      reject "rejected" "Could not replay the original statement"
  return {lock, imported := code, selection, spec, query, digest, source, translation}

def Archive.checkCurrent (old : Archive) (path : FilePath) : IO Unit := do
  let (lock, source, code, spec) ← try readQuery path catch _ =>
    reject "stale" "The reviewed query is no longer available"
  unless lock == old.lock && source == old.source && code == old.imported && spec == old.spec do
    reject "stale" "The reviewed query changed during verification"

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
