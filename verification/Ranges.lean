import Lean

/- The inventory script prefixes the frozen project imports, then calls
   this function with the complete list of roots. Walk the kernel terms, including private
   and opaque helpers. Declaration ranges are for attribution only. -/
open Lean

def measureDependencies (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := roots
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | throwError "unknown imported declaration {name}"
    let mod := env.header.moduleNames[i.toNat]!
    -- External dependencies cannot import any project declaration.
    unless (`Theseus).isPrefixOf mod do continue
    let some info := env.checked.get.find? name | throwError "missing term for {name}"
    let mut deps := info.type.getUsedConstants
    if let some val := info.value? (allowOpaque := true) then
      deps := deps ++ val.getUsedConstants
    if let .inductInfo ind := info then deps := deps ++ ind.ctors.toArray
    todo := deps.toList ++ todo
    let r ← findDeclarationRanges? name
    let start := (r.map (·.range.pos.line)).getD 0
    let stop := (r.map (·.range.endPos.line)).getD 0
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .inductInfo _ => "inductive"
      | _ => "definition"
    let localDeps := deps.filter fun n =>
      match env.getModuleIdxFor? n with
      | some j => (`Theseus).isPrefixOf env.header.moduleNames[j.toNat]!
      | none => false
    IO.println <| Json.compress <| Json.arr #[toJson name.toString, toJson mod.toString,
      toJson kind, toJson start, toJson stop, toJson (localDeps.map (·.toString))]
