import tests.framework.KernelDeps

/-! Check the complete imported module payload in addition to named
    roots. This includes generated helpers, private definitions and
    named controls saved in the compiled environment. -/
namespace Theseus.Tests
open Lean

def moduleRoots (env : Environment) (modules : List Name) : CoreM (List Name) := do
  unless modules.Nodup && !modules.isEmpty do throwError "expected a nonempty list of distinct modules"
  let mut roots := []
  for target in modules do
    let some idx := env.header.moduleNames.idxOf? target
      | throwError "missing imported module {target}"
    let decls := env.header.moduleData[idx]!.constants
    if decls.isEmpty then throwError "empty imported module {target}"
    for decl in decls do
      let some owner := env.getModuleIdxFor? decl.name
        | throwError "unresolved declaration {decl.name} in {target}"
      unless env.header.moduleNames[owner.toNat]! == target do
        throwError "declaration {decl.name} belongs to a different import"
      roots := decl.name :: roots
  return roots

def checkModules (env : Environment) (modules blocked need : List Name) : CoreM Unit := do
  checkPass env (← moduleRoots env modules) blocked need

end Theseus.Tests
