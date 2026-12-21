import Theseus.Framework.ProofData
import Theseus.Framework.Revalidate
import Lean.Elab.Term

/-! Reopen an abstracted local argument of a checked plan. Deserialization
only produces a proposed expression. Check the application in the current
environment and context, then embed that expression in the enclosing proof.
The surrounding theorem must independently establish current input matching
and the new sibling. No object or declaration can be installed by this reader. -/
namespace Theseus.Framework.ProofRecall
open Lean Meta Elab Term

def load (name : String) : TermElabM Lean.Expr := do
  unless name.endsWith ".dag.json" && name.toList.head?.any Char.isAlpha &&
      name.toList.all (fun c => c.isAlphanum || ['.', '_', '-'].contains c) do
    throwError "expected a local proof data basename"
  let src : System.FilePath := ← getFileName
  let path := src.withFileName name
  unless (← path.symlinkMetadata).type == .file do throwError "expected regular proof data"
  let maxSize := 8 * 1024 * 1024
  let bytes ← IO.FS.withFile path .read (fun h => h.read (maxSize + 1).toUSize)
  unless bytes.size ≤ maxSize do throwError "proof data exceeds byte budget"
  let some raw := String.fromUTF8? bytes | throwError "invalid UTF-8 in proof data"
  let .ok candidate := ProofData.decode raw | throwError "invalid proof data"
  return candidate

def applyChecked (candidate arg expected : Lean.Expr) : TermElabM Lean.Expr := do
  let expected ← instantiateMVars expected
  let arg ← instantiateMVars arg
  unless candidate.isLambda && !(candidate.hasFVar || candidate.hasMVar ||
      candidate.hasLooseBVars || candidate.hasLevelParam || candidate.hasSorry) do
    throwError "expected a closed local proof abstraction"
  unless expected.isAppOf ``Revalidate.Plan.Checked && !expected.hasMVar &&
      arg.isFVar && !arg.hasMVar do
    throwError "expected a settled local plan judgment and a local argument"
  let env ← getEnv
  for name in candidate.getUsedConstants do
    let some info := env.checked.get.find? name
      | throwError "missing proof dependency {name}"
    if info.isUnsafe || info.isPartial then
      throwError "unsupported proof dependency {name}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains name do
        throwError "unapproved assumption {name}"
  let proposed := mkApp candidate arg
  let .ok ty := Kernel.check env (← getLCtx) proposed
    | throwError "invalid proof application in current context"
  unless ← isDefEq ty expected do
    throwError "local proof has different typed inputs"
  return proposed

elab "cpp_reopen% " name:str x:term:arg : term <= ty => do
  applyChecked (← load name.getString) (← elabTermAndSynthesize x none) ty

end Theseus.Framework.ProofRecall
