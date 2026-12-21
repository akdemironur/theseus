import KernelDeps

/-! Track the export surface and proof sizes downstream of isolated edits.
    Only generated copies in the selected package have module names with
    the Trial prefix. Checked declaration names stay unchanged. -/
namespace PruneAudit
open Lean Theseus.Tests

private def nodes (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => do return 1 + (← nodes f) + (← nodes a)
    | .lam _ t b _ | .forallE _ t b _ => do return 1 + (← nodes t) + (← nodes b)
    | .letE _ t v b _ => do return 1 + (← nodes t) + (← nodes v) + (← nodes b)
    | .mdata _ t | .proj _ _ t => do return 1 + (← nodes t)
    | _ => pure 1
  modify (·.insert e n)
  return n

def record (env : Environment) : CoreM Unit := do
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.toString.startsWith "Trial" do continue
    let mut declarations := #[]
    for info in data.constants do
      let val := info.value? (allowOpaque:=true)
      let count := (val.map (fun e => ((nodes e).run {}).1)).getD 0
      declarations := declarations.push (Json.mkObj [
        ("name",toJson info.name.toString), ("typeHash",toJson (toString (hash info.type))),
        ("typeNodes",toJson (((nodes info.type).run {}).1)), ("valueNodes",toJson count),
        ("references",toJson ((val.map fun v => v.getUsedConstants.toList.map Name.toString).getD []))])
    logInfo (Json.mkObj [("module",toJson mod.toString),
      ("imports",toJson (data.imports.map fun i => i.module.toString)),
      ("declarations",Json.arr declarations)]).compress

def order (registry : Name) (expected : Array Name) : CoreM Unit := do
  let entries ← labelled registry
  unless entries == expected do
    throwError "registration drift in {registry}, got {entries}"
  logInfo (Json.mkObj [("registry",toJson registry.toString),
    ("entries",toJson (entries.map Name.toString))]).compress

end PruneAudit
