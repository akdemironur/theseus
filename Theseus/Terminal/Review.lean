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
  selection : Json
  spec : String
  query : Query.Reviewed
  digest : String
  source : Json
  translation : String

/-- Review only the original statement and import. No original proof,
    cached object or helper module is copied to the temporary checker. -/
def review (rt : Runtime) (folder : FilePath) (digest : String) (timeout : Nat) : IO Archive := do
  for name in ["contract.lock.json","Imported.lean","Spec.lean","source.json"] do
    unless ← (folder/name).pathExists do reject "missing_input" s!"Missing reviewed file {folder/name}"
  let lock ← read (folder/"contract.lock.json")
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
  let code ← IO.FS.readFile (folder/"Imported.lean")
  let source ← read (folder/"source.json")
  let translation := str lock "translation"
  let receipt ← sha (without source ["translation"]).compress
  unless (← IO.FS.readFile (folder/"Spec.lean")) == spec && (← sha code) == translation &&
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
  return {selection, spec, query, digest, source, translation}

end Query
end Theseus.Terminal
