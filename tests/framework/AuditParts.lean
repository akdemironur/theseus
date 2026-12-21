import tests.framework.AuditModules

/-! Different imports can independently force an equation theorem of a
    shared definition. Retain each occurrence and audit its own proof
    body, including dependencies absent from the name-resolved copy.
    For single-owner groups use the stricter checkModules. -/
namespace Theseus.Tests
open Lean

def checkParts (env : Environment) (modules blocked need : List Name) : CoreM Unit := do
  unless modules.Nodup && !modules.isEmpty do
    throwError "expected a nonempty list of distinct modules"
  let mut roots := []
  for target in modules do
    let some idx := env.header.moduleNames.idxOf? target
      | throwError "missing imported module {target}"
    let decls := env.header.moduleData[idx]!.constants
    if decls.isEmpty then throwError "empty imported module {target}"
    for decl in decls do
      let some owner := env.getModuleIdxFor? decl.name
        | throwError "unresolved declaration {decl.name} in {target}"
      let resolved := env.header.moduleNames[owner.toNat]!
      if resolved != target then
        let some (.thmInfo actual) := env.checked.get.find? decl.name
          | throwError "duplicate non-theorem {decl.name}"
        let .thmInfo localProof := decl
          | throwError "expected theorem occurrence {decl.name}"
        unless actual.levelParams == localProof.levelParams &&
            actual.type.equal localProof.type do
          throwError "changed duplicate signature {decl.name} in {target}"
        logInfo m!"proof occurrence {decl.name} in {target} also resolves in {resolved}"
      roots := decl.name :: decl.type.getUsedConstants.toList ++ roots
      if let some value := decl.value? (allowOpaque := true) then
        roots := value.getUsedConstants.toList ++ roots
  checkPass env roots blocked need

end Theseus.Tests
