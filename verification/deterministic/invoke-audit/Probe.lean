import Lean

/-! Import-only companion to verification/Surface.lean. The driver prefixes a
single existing worker import. Keep the flat package modules, operation
labels, dispatcher hooks and private helpers in the same query. -/
open Lean

namespace InvocationProbe

private def internal (m : Name) : Bool :=
  ![`Init, `Std, `Lean, `Qq, `Batteries, `Iris, `Lake].any (·.isPrefixOf m)

private def owner (env : Environment) (key : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? key
  return env.header.moduleNames[idx.toNat]!

private def project (env : Environment) (key : Name) :=
  (owner env key).any internal

private def procedures {α : Type} (env : Environment) (tag : String)
    (attr : KeyedDeclsAttribute α) : List (String × String × Name) := Id.run do
  let mut rows := []
  for (key, _) in (attr.ext.getState env).table.toList do
    for row in attr.getEntries env key do
      if project env row.declName then
        rows := (tag, key.toString, row.declName) :: rows
  return rows.reverse

private def emit (key : String) (fields : List Json) : IO Unit :=
  IO.println (Json.arr (#[toJson key] ++ fields.toArray)).compress

private def probe (env : Environment) (handlers : List (String × String × Name)) :
    CoreM Unit := do
  let mut todo := []
  let mut registry := handlers
  let mut seen : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !internal m then continue
    let imports := data.imports.map (·.module)
    emit "module" [toJson m, toJson imports]
    let worker := (`tests.framework.invoke).isPrefixOf m || m == `RegistrationProbe
    for c in data.constants do
      if worker then todo := c.name :: todo
      let resolved := owner env c.name
      if resolved != some m then
        emit "alias" [toJson m, toJson c.name, toJson resolved]
      if (worker || (`Theseus.Applications).isPrefixOf m || !( (`Theseus).isPrefixOf m)) &&
          Meta.isInstanceCore env c.name then
        registry := ("instance", "", c.name) :: registry
  for (key, _) in (← labelExtensionMapRef.get).toList do
    if key.toString.startsWith "cpp_" then
      emit "key" [toJson key]
      for n in ← labelled key do registry := ("label", key.toString, n) :: registry
  for (tag, key, n) in registry do
    emit "register" [toJson tag, toJson key, toJson n]
    todo := n :: todo
  while let n :: tail := todo do
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some m := owner env n | throwError "missing module for {n}"
    let some c := env.checked.get.find? n | throwError "missing declaration {n}"
    let tp := c.type.getUsedConstants.filter (project env)
    let value := c.value? (allowOpaque := true)
    let mut direct := (value.map (·.getUsedConstants)).getD #[]
    if let .inductInfo i := c then direct := direct ++ i.ctors.toArray
    direct := direct.filter (project env)
    let range ← findDeclarationRanges? n
    let kind := match c with
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | _ => "structural"
    emit "decl" [toJson n, toJson m, toJson kind, toJson (isPrivateName n),
      toJson ((range.map (·.range.pos.line)).getD 0),
      toJson ((range.map (·.range.endPos.line)).getD 0),
      toJson tp, toJson direct]
    todo := tp.toList ++ direct.toList ++ todo

set_option maxHeartbeats 50000000 in
run_meta do
  let env ← getEnv
  let handlers := procedures env "macro" Elab.macroAttribute ++
    procedures env "command" Elab.Command.commandElabAttribute ++
    procedures env "tactic" Elab.Tactic.tacticElabAttribute ++
    procedures env "term" Elab.Term.termElabAttribute
  probe env handlers

end InvocationProbe
