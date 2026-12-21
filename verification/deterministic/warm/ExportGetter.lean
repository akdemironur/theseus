import MeasuredCount
import MeasuredReset
import Theseus.Framework.ProofData

/-! The original getter declaration both defines and consumes a local theorem.
    Export only its closed lambda. The edited program must supply its own selection. -/
namespace ExportGetter
open Lean Theseus.Framework

private def abstractA : Prop :=
  ∀ {p : Theseus.Program} (d : Definition p) (f : Member p),
    Observers.Selected Observers.a d f → Observers.GoalA p d.key

private def abstractB : Prop :=
  ∀ {p : Theseus.Program} (d : Definition p) (f : Member p),
    Observers.Selected Observers.b d f → Observers.GoalB p d.key

private structure Profile where
  owner : Name
  parent : Name
  binder : Name
  getter : Name
  program : Name
  method : Name
  field : Name
  goal : Name
  general : Name
  file : String

private def count : Profile :=
  ⟨`MeasuredCount,``Observers.retainedA,`carryA,``Observers.a,``Pair.a,``Accumulator.getDef,
    ``Accumulator.valueDef,``Observers.GoalA,``abstractA,"getterA.dag.json"⟩

private def reset : Profile :=
  ⟨`MeasuredReset,``Observers.retainedB,`carryB,``Observers.b,``Pair.b,``Observers.oldB,
    ``OwnerDestroy.ptrB,``Observers.GoalB,``abstractB,"getterB.dag.json"⟩

private def check (env : Environment) (value expected : Expr) : CoreM Unit := do
  if value.hasSorry || value.hasLooseBVars || value.hasFVar || value.hasMVar ||
      value.hasLevelParam then throwError "expected a closed getter proof"
  let .ok type := Kernel.check env {} value | throwError "kernel rejected getter proof"
  unless Kernel.isDefEqGuarded env {} type expected do throwError "wrong getter judgment"

private def extract (p : Profile) (body : Expr) : Except String (Expr × Expr) := do
  let .letE name selTy sel (.letE localName ty fn app _) _ := body
    | throw "expected local selection followed by local getter"
  let args := #[mkConst p.getter,mkConst p.program,mkConst p.method,mkConst p.field]
  unless name.eraseMacroScopes == `sel && localName.eraseMacroScopes == p.binder &&
      selTy.equal (mkAppN (mkConst ``Observers.Selected) args) &&
      sel.isAppOfArity ``Observers.Selected.mk 12 &&
      ((sel.getAppArgs.extract 0 4).zip args).all (fun (x,y) => x.equal y) do
    throw "wrong local selection"
  -- Inside this let the function is variable 0 and the selection is variable 1.
  unless app.equal (mkApp4 (mkBVar 0) (mkConst p.program) (mkConst p.method)
      (mkConst p.field) (mkBVar 1)) do throw "detached getter application"
  let .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ proof _) _) _) _ := fn
    | throw "expected four getter binders"
  if fn.hasLooseBVars || ty.hasLooseBVars || fn.hasFVar then throw "captured outer selection"
  -- Follow the fourth parameter under all intervening lambdas and lets.
  let marker := mkFVar ⟨`localSelection⟩
  let used := (proof.instantiate1 marker).find? fun e =>
    e.isAppOf ``Observers.Selected.observe && e.getAppArgs.contains marker
  unless used.isSome do throw "unused abstract selection"
  return (ty,fn)

private def prepare (env : Environment) (p : Profile) : CoreM (String × Json) := do
  let some idx := env.getModuleIdxFor? p.parent | throwError "missing import {p.parent}"
  unless env.header.moduleNames[idx.toNat]! == p.owner &&
      (env.header.moduleData.filter (·.constNames.contains p.parent)).size == 1 do
    throwError "wrong or ambiguous owner of {p.parent}"
  let some (.thmInfo th) := env.checked.get.find? p.parent | throwError "expected theorem {p.parent}"
  let key := mkApp2 (mkConst ``Definition.key) (mkConst p.program) (mkConst p.method)
  let expected := mkApp2 (mkConst p.goal) (mkConst p.program) key
  unless th.levelParams.isEmpty && th.type.equal expected do throwError "changed parent {p.parent}"
  check env th.value expected
  -- Canonicalization removes metadata only. Do not beta-reduce the use edge.
  let body ← ofExcept (ProofData.decode (← ofExcept (ProofData.encode th.value)))
  let (ty,fn) ← ofExcept (extract p body)
  unless Kernel.isDefEqGuarded env {} ty (mkConst p.general) do throwError "changed local type"
  check env fn (mkConst p.general)
  let bytes ← ofExcept (ProofData.encode fn)
  let term ← ofExcept (ProofData.decode bytes)
  unless term.equal fn do throwError "changed getter after serialization"
  check env term (mkConst p.general)
  for n in term.getUsedConstants do
    let some origin := env.getModuleIdxFor? n | throwError "unknown dependency {n}"
    if [`MeasuredCount,`MeasuredReset,`OldGetter].contains env.header.moduleNames[origin.toNat]! then
      throwError "local proof depends on producer {n}"
  -- This variant has the same type but uses a copy of the evidence.
  let .letE n t v rest flag := body | throwError "missing selection"
  let detached := Expr.letE n t v ((rest.instantiate1 v).liftLooseBVars 0 1) flag
  check env detached expected
  let .error "detached getter application" := extract p detached
    | throwError "accepted detached selection"
  let report := Json.mkObj [("schema","theseus.getter-export/1"), ("owner",toJson p.owner),
    ("parent",toJson p.parent), ("local",toJson p.binder), ("source",toJson ["let.body","let.value"]),
    ("program",toJson p.program), ("method",toJson p.method), ("field",toJson p.field),
    ("getter",toJson p.getter), ("consumer",toJson ``Observers.Selected.observe),
    ("functionIndex",toJson 0), ("selectionIndex",toJson 1), ("type",toJson (toString ty)), ("kernelChecked",toJson true),
    ("rejectedDetached",toJson true), ("file",toJson p.file), ("bytes",toJson bytes.utf8ByteSize),
    ("direct",toJson term.getUsedConstants)]
  return (bytes,report)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
run_meta do
  let env ← getEnv
  let exports ← [count,reset].mapM fun p => do
    let (bytes,report) ← prepare env p
    return (p.file,bytes,report)
  for (file,bytes,report) in exports do
    IO.FS.withFile file .writeNew fun h => h.putStr bytes
    IO.println report.compress

end ExportGetter
