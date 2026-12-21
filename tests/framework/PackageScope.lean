import tests.framework.AuditParts

/-! Source packages use flat application modules. Enforce the complete
    allowed set at the import boundary, including modules whose values
    are unused by the public roots. Then check all raw proof occurrences. -/
namespace Theseus.Tests
open Lean

def checkScope (env : Environment) (names : List Name) : CoreM Unit := do
  let tools := [`tests.framework.KernelDeps,`tests.framework.AuditModules,
    `tests.framework.AuditParts,`tests.framework.PackageScope]
  let standard := [`Init,`Lean,`Std,`Lake,`Iris,`Qq,`Batteries,`Theseus]
  for mod in env.header.moduleNames do
    unless names.contains mod || tools.contains mod || standard.any (·.isPrefixOf mod) do
      throwError "out-of-scope module {mod}"
  for key in [`cpp_operation,`cpp_ledger,`cpp_initializer,`cpp_resource] do
    if (← labelExtensionMapRef.get).contains key then
      for decl in ← labelled key do
        let some idx := env.getModuleIdxFor? decl
          | throwError "unresolved registration {decl} in {key}"
        let mod := env.header.moduleNames[idx.toNat]!
        unless (`Theseus).isPrefixOf mod do
          throwError "unexpected package registration {decl} from {mod} in {key}"

def checkPackage (env : Environment) (names required : List Name) : CoreM Unit := do
  checkScope env names
  checkParts env names [] required

end Theseus.Tests
