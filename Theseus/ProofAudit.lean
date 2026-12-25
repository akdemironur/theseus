import Lean

/-! Development checks on checked declarations. The standalone replay
checker and the installed proof library do not import this module. -/
namespace Theseus.ProofAudit
open Lean

private def blockedBy (banned : NameSet) : Name → Bool
  | .anonymous => banned.contains .anonymous
  | n@(.str p _) | n@(.num p _) => banned.contains n || blockedBy banned p

/-- Follow types, proof terms, opaque bodies and constructor types. Bans
apply to prefixes, while module isolation uses exact declaration names. -/
def audit (label : String) (roots banned required : List Name)
    (isolated : NameSet := {}) : CoreM Unit := do
  if roots.isEmpty then throwError "{label} has no declarations to check"
  let env := (← getEnv).checked.get
  let blocked := NameSet.ofList banned
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while let c :: more := todo do
    todo := more
    if seen.contains c then continue
    seen := seen.insert c
    if isolated.contains c || blockedBy blocked c then
      throwError "{label} depends on {c}"
    let some info := env.find? c | throwError "unknown declaration {c}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains c do
        throwError "{label} depends on unapproved assumption {c}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some value := info.value? (allowOpaque := true) then
      todo := value.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  for c in required do
    unless seen.contains c do throwError "{label} no longer uses {c}"

end Theseus.ProofAudit
