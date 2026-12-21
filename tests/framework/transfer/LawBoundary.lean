import tests.framework.AuditModules

/-! A deliberately narrow supply of mathematical facts. The reviewer fixes
the general names in Init. An input may expose each one once by direct
forwarding, with exactly the same telescope. No arbitrary theorem proving,
auxiliary declaration or hidden proof edge is admitted in these inputs. -/
namespace Theseus.Tests.LawBoundary
open Lean

def direct (body ty : Expr) (law : Name) : Bool := Id.run do
  let mut e := body
  let mut t := ty
  let mut n := 0
  while e.isLambda do
    if !t.isForall || e.bindingDomain! != t.bindingDomain! then return false
    t := t.bindingBody!
    e := e.bindingBody!
    n := n + 1
  if !e.isAppOfArity law n || !e.getAppFn.equal (mkConst law) then return false
  let args := e.getAppArgs
  for i in [:n] do
    if !args[i]!.equal (mkBVar (n-1-i)) then return false
  return true

def inspect (env : Environment) (alias law : Name) : Except String Unit := do
  let some (.thmInfo given) := env.checked.get.find? alias | throw "expected theorem"
  let some (.thmInfo expected) := env.checked.get.find? law | throw "expected general law"
  let some base := env.getModuleIdxFor? law | throw "missing origin"
  unless (`Init).isPrefixOf env.header.moduleNames[base.toNat]! do throw "non-core law"
  unless given.levelParams.isEmpty && expected.levelParams.isEmpty &&
      given.type == expected.type do throw "different law type"
  unless direct given.value expected.type law do throw "unexpected proof body"

def review (env : Environment) (source : Name) (table : List (Name × Name)) :
    Except String Unit := do
  unless !table.isEmpty && (table.map Prod.fst).Nodup && (table.map Prod.snd).Nodup do
    throw "invalid law table"
  let some idx := env.getModuleIdx? source | throw "missing law input"
  let data := env.header.moduleData[idx.toNat]!
  unless data.imports.all (fun i => i.module == `Init) do throw "additional imports"
  unless data.constants.size == table.length do throw "unreviewed declarations"
  for (alias,law) in table do
    unless env.getModuleIdxFor? alias == some idx &&
        (env.header.moduleData.filter (·.constNames.contains alias)).size == 1 do
      throw "wrong or duplicate owner"
    inspect env alias law

end Theseus.Tests.LawBoundary
