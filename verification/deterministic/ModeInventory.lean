import Lean

/- Only inventory. Do not infer checking of a physical theorem from its presence in this environment. -/
open Lean

private def emit (row : List Json) : IO Unit := IO.println (Json.arr row.toArray).compress

private def owner (env : Environment) (id : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? id
  return env.header.moduleNames[idx.toNat]!

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root :: rest := args | throw (IO.userError "missing root")
  let env ← importModules #[{module := root.toName}] {}
  let h := env.header
  unless h.trustLevel == 0 && h.moduleNames.size == h.moduleData.size do
    throw (IO.userError "incomplete inventory")
  let mut names : NameSet := {}
  for mod in rest do
    let some idx := h.moduleNames.idxOf? mod.toName | throw (IO.userError "missing module")
    let data := h.moduleData[idx]!
    unless !data.isModule && data.constNames == data.constants.map (·.name) do
      throw (IO.userError "unsupported object")
    for n in data.constNames do
      names := names.insert n
  for mod in h.moduleNames, data in h.moduleData do
    emit [toJson "module", toJson mod.toString, toJson (data.imports.map (·.module.toString))]
    for n in data.constNames, i in [:data.constNames.size] do
      if names.contains n then
        let some resolved := owner env n | throw (IO.userError "missing owner")
        unless data.constants[i]!.name == n do
          throw (IO.userError "shifted declaration")
        let kind := match data.constants[i]! with
          | .thmInfo _ => "theorem"
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | _ => "structural"
        emit [toJson "slot", toJson mod.toString, toJson i, toJson n.toString,
              toJson resolved.toString, toJson kind]
