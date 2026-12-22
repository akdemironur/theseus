import Theseus.Terminal.Build
import Lean.Data.Lsp.Communication

/-! Internal stdio client for the pinned Lean version. One outstanding document
    request. A complete diagnostic publication for that version is required. -/
namespace Theseus.Terminal.Server
open Lean System

private abbrev config : IO.Process.StdioConfig :=
  {stdin := .piped, stdout := .piped, stderr := .null}

structure Live where
  process : IO.Process.Child config
  uri : String
  revision : IO.Ref Nat
  timeout : Nat
  cancel : FilePath

private def Live.send (s : Live) (fields : List (String × Json)) : IO Unit := do
  let h := IO.FS.Stream.ofHandle s.process.stdin
  h.writeSerializedLspMessage (obj (("jsonrpc",js "2.0") :: fields)).compress

private def Live.notify (s : Live) (method : String) (params : Json) : IO Unit :=
  s.send [("method",js method), ("params",params)]

private def Live.request (s : Live) (method : String) (params : Json) (id : Nat) : IO (Option Json) := do
  s.send [("method",js method), ("params",params), ("id",toJson id)]
  let h := IO.FS.Stream.ofHandle s.process.stdout
  let mut pub := none
  for _ in [:8192] do
    let packet ← IO.ofExcept (Json.parse (← h.readLspMessageAsString))
    let rpc := str packet "method"
    if !rpc.isEmpty then
      if !(field packet "id").isNull then
        s.send [("id",field packet "id"), ("error",obj [("code",toJson (-32601 : Int)),
          ("message",js "Unsupported request")])]
      if rpc == "textDocument/publishDiagnostics" then
        let doc := field packet "params"
        if str doc "uri" == s.uri && num doc "version" == id then pub := some doc
    else
      unless num packet "id" == id && (field packet "error").isNull do
        reject "interrupted" s!"Failed Lean request {method}" [("reply",packet)]
      return pub
  reject "budget_exhausted" "Lean message limit"

def Live.abort (s : Live) : IO Unit := do
  try
    if (← s.process.tryWait).isNone then s.process.kill
    discard s.process.wait
  catch _ => pure ()

private def Live.bounded {α} (s : Live) (action : IO α) : IO α := do
  let deadline := (← IO.monoMsNow) + 1000*s.timeout
  let task ← IO.asTask action .dedicated
  repeat
    if let .finished ← IO.getTaskState task then break
    if ← s.cancel.pathExists then
      IO.FS.removeFile s.cancel
      s.abort
      reject "interrupted" "Cancelled. Reload the project."
    if (← IO.monoMsNow) ≥ deadline then
      s.abort
      reject "budget_exhausted" "Session timeout. Reload the project."
    IO.sleep 5
  match task.get with
  | .ok x => return x
  | .error e => throw e

def start (b : Build) (stop : FilePath) : IO Live := do
  let child ← IO.Process.spawn {config with cmd := b.rt.lean.toString, args := #["--server","-j1"], cwd := some b.work, env := b.rt.localEnv b.work}
  let s : Live := ⟨child, Uri.pathToUri (b.work/"Proof.lean"), ← IO.mkRef 0,b.timeout,stop⟩
  try
    s.bounded do
      let caps := Json.parse "{\"lean\":{\"incrementalDiagnosticSupport\":false},\"textDocument\":{\"publishDiagnostics\":{\"versionSupport\":true}}}"
      discard <| s.request "initialize" (obj [("processId",toJson (← IO.Process.getPID).toNat),
        ("rootUri",js (Uri.pathToUri b.work)), ("capabilities",← IO.ofExcept caps)]) 0
      s.notify "initialized" (obj [])
    return s
  catch e =>
    s.abort
    throw e

def Live.observe (s : Live) (text : String) : IO (Array Json × Nat) := s.bounded do
  let v := (← s.revision.get)+1
  s.revision.set v
  let doc := obj [("uri",js s.uri),("version",toJson v)]
  if v == 1 then
    let full := doc.mergeObj (obj [("languageId",js "lean4"),("text",js text)])
    s.notify "textDocument/didOpen" (obj [("dependencyBuildMode",js "never"),("textDocument",full)])
  else
    s.notify "textDocument/didChange" (obj [("textDocument",doc),
      ("contentChanges",.arr #[obj [("text",js text)]])])
  let some pub ← s.request "textDocument/waitForDiagnostics" doc v
    | reject "interrupted" s!"No diagnostics for Lean revision {v}. Reload the project."
  let msgs := (rows pub "diagnostics").map fun d =>
    let start := field (field d "range") "start"
    let pos := obj [("line",toJson (num start "line"+1)),("column",field start "character")]
    obj [("severity",js (if num d "severity" ≤ 2 then "error" else "info")),
      ("pos",pos),("data",field d "message")]
  return (msgs,v)

end Theseus.Terminal.Server
