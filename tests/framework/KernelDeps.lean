import Lean

/-! Focused positive and negative dependency checks for local proof
    comparisons. Follow types, opaque values and constructors with the
    same traversal as scripts/VerifyAudit.lean.in. -/
namespace Theseus.Tests
open Lean

def checkPass (env : Environment) (roots blocked need : List Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while let name :: more := todo do
    todo := more
    if seen.contains name then continue
    seen := seen.insert name
    if blocked.any (·.isPrefixOf name) then throwError "{roots} depends on forbidden {name}"
    let some info := env.checked.get.find? name | throwError "missing declaration {name}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains name do
        throwError "unapproved assumption {name} in {roots}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some value := info.value? (allowOpaque := true) then
      todo := value.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  for name in need do
    unless seen.contains name do throwError "{roots} missing required dependency {name}"

end Theseus.Tests
