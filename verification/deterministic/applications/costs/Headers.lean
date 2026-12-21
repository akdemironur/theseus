import Lean.Elab.Import

/-! Read headers without elaborating commands or loading proof objects.
    The caller supplies a separate project source path for each scope. -/
open Lean

private structure Request where
  key : String
  source : String
  roots : List String
  deriving FromJson

private def inspectHeader (q : Request) : IO Json := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile q.source) q.key
  let (header, _, messages) ← Parser.parseHeader ctx
  if !messages.toList.isEmpty then
    throw (IO.userError s!"unexpected parser message in {q.key}")
  let deps := Elab.headerToImports header false
  let items := header.raw[2].getArgs
  unless items.size == deps.size do throw (IO.userError s!"import count for {q.key}")
  let roots : SearchPath := q.roots.map System.FilePath.mk
  let mut out := #[]
  for item in items, dep in deps do
    let some start := item.getPos? | throw (IO.userError s!"missing position in {q.key}")
    let target ← roots.findModuleWithExt "lean" dep.module
    out := out.push (Json.mkObj [
      ("line", toJson (ctx.fileMap.toPosition start).line),
      ("name", toJson dep.module.toString), ("path", toJson (target.map toString)),
      ("all", toJson dep.importAll), ("meta", toJson dep.isMeta),
      ("exported", toJson dep.isExported)])
  return Json.mkObj [("key", toJson q.key), ("imports", toJson out)]

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let requests : Array Request ← IO.ofExcept (Json.parse raw >>= fromJson?)
  for req in requests do IO.println (← inspectHeader req).compress
