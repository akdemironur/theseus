import MeasuredCount
import MeasuredReset
import tests.framework.KernelDeps

/-! Check the evidence used for the stored winner in each installed local
proof. Retained.lean separately follows the output through both siblings.
The audit records proof structure. Kernel reductions are outside its scope. -/
namespace RankAudit
open Lean Theseus.Tests Theseus.Framework Theseus.Framework.Revalidate

private structure Job where
  ns : Name
  program : Name
  owner : Name
  source : Name
  file : String

private def Job.cert (j : Job) := j.ns ++ `oldRanking
private def Job.parameters (j : Job) : Array Expr :=
  #[mkConst (j.ns ++ `Args), mkConst (j.ns ++ `plan), mkConst (j.ns ++ `law),
    mkApp2 (mkConst (j.ns ++ `world)) (mkBVar 0) (mkConst j.program),
    mkApp (mkConst (j.ns ++ `prior)) (mkBVar 0)]

private def theoremAt (env : Environment) (name owner : Name) : CoreM TheoremVal := do
  let some idx := env.getModuleIdxFor? name | throwError "missing module for {name}"
  unless env.header.moduleNames[idx.toNat]! == owner &&
      (env.header.moduleData.filter (·.constNames.contains name)).size == 1 do
    throwError "wrong or ambiguous owner for {name}"
  let some (.thmInfo t) := env.checked.get.find? name | throwError "expected theorem {name}"
  return t

private def ranking (j : Job) (t : TheoremVal) : Except String Expr := do
  let .forallE _ dom claim .default := t.type | throw "certificate binder"
  let a := j.parameters
  let lhs := mkApp3 (mkConst ``Plan.resolve) a[0]! a[3]! a[1]!
  let rhs := mkApp3 (mkConst ``Plan.Receipt.answer) a[0]! a[1]! a[4]!
  unless t.levelParams.isEmpty && dom.equal a[0]! && claim.isAppOfArity ``Eq 3 &&
      claim.getAppArgs[0]!.equal (mkApp (mkConst ``Plan.Answer) a[1]!) &&
      claim.appFn!.appArg!.equal lhs && claim.appArg!.equal rhs do
    throw "different resolved answer or old world"
  return claim

private def fields (j : Job) (candidate : Expr) : Except String (Array Expr) := do
  let .lam _ dom b .default := candidate | throw "expected a closed abstraction"
  unless dom.equal j.parameters[0]! && b.isAppOfArity ``Plan.Checked.mk 12 do
    throw "expected the local checked plan"
  let args := b.getAppArgs
  for (actual,expected) in (args.extract 0 5).zip j.parameters do
    unless actual.equal expected do throw "different local input"
  -- Compare as syntax. Proof irrelevance would admit a reconstructed winner.
  unless args[9]!.equal (mkApp (mkConst j.cert) (mkBVar 0)) do
    throw "not the stored winner"
  return args

-- Both substitutions still prove the original plan. The second even keeps
-- the certificate as a dependency, in a let that contributes nothing.
private def controls (env : Environment) (j : Job) (claim candidate : Expr)
    (args : Array Expr) : CoreM Unit := do
  let eq := claim.getAppArgs
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) eq[0]! eq[2]!
  let hidden := mkLet `unused claim args[9]! (refl.liftLooseBVars 0 1) false
  unless hidden.getUsedConstants.contains j.cert && !refl.getUsedConstants.contains j.cert do
    throwError "bad certificate control"
  let expected := mkForall `a .default args[0]! (mkAppN (mkConst ``Plan.Checked) j.parameters)
  let check (term : Expr) : CoreM Unit := do
    let .ok ty := Kernel.check env {} term | throwError "ill-typed plan or control"
    unless Kernel.isDefEqGuarded env {} ty expected do throwError "different local judgment"
  check candidate
  for fallback in [refl,hidden] do
    let body := mkAppN (mkConst ``Plan.Checked.mk) (args.set! 9 fallback)
    let bad := mkLambda `a .default args[0]! body
    check bad
    let .error "not the stored winner" := fields j bad
      | throwError "accepted a reflexive winner"

private def inputs (value candidate : Expr) : Except String (Array Expr) := do
  let .lam _ _ (.lam _ _ (.letE _ ft file (.letE _ atype accepted node true) false) _) _ :=
    value | throw "missing receipt"
  let .letE _ _ old (.letE _ ct current body _) true := node | throw "missing plan"
  unless file.isAppOfArity ``File.mk 3 && accepted.isAppOfArity ``Plan.Accepted.mk 8 &&
      current.isAppOfArity ``Plan.Matches.mk 8 && old.equal (mkApp candidate (mkBVar 3)) &&
      body.isAppOfArity ``And.casesOn 5 do throw "different consumer"
  let call := body.getAppArgs[3]!
  unless call.isAppOfArity ``Plan.Checked.exchange 12 do throw "missing exchange"
  for (arg,i) in (call.getAppArgs.extract 7 12).zip #[3,1,0,2,4] do
    unless arg.equal (mkBVar i) do throw "detached exchange input"
  return #[ft,file,atype,accepted,ct,current]

private def audit (env : Environment) (j : Job) : CoreM Unit := do
  let cert ← theoremAt env j.cert j.source
  let claim ← ofExcept (ranking j cert)
  let parent ← theoremAt env (j.ns ++ `exchanged) j.owner
  let path := (← findOLean j.owner).withFileName j.file
  unless (← path.symlinkMetadata).type == .file do throwError "missing regular proof data"
  let raw ← IO.FS.withFile path .read fun h => h.read 8388609
  let some text := String.fromUTF8? raw | throwError "invalid proof encoding"
  let candidate ← ofExcept (ProofData.decode text)
  let args ← ofExcept (fields j candidate)
  let live ← ofExcept (inputs parent.value candidate)
  controls env j claim candidate args
  -- The entire parent necessarily refers to resolve in its statement.
  -- Inspect only the data, current validation and other constructor arguments.
  let rest := args.extract 0 9 ++ args.extract 10 12 ++ live
  let roots := (rest.flatMap (·.getUsedConstants)).toList
  checkPass env roots [j.cert,``Plan.resolve,``Policy.choose,``Plan.encode,
    `Theseus.Framework.Revalidate.ChoiceTrace]
    [``Plan.readBack,``Plan.capture,``Plan.Accepted,``Plan.Matches,j.ns ++ `prior]
  IO.println s!"{j.cert} at Checked.mk[9], consumed at exchange[8], rejected reflexive and unused-certificate controls"

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
run_meta do
  let env ← getEnv
  audit env ⟨`Count.Replay,`Pair.a,`MeasuredCount,`RankCount,"count.dag.json"⟩
  audit env ⟨`OwnerReset.Replay,`Pair.b,`MeasuredReset,`RankReset,"reset.dag.json"⟩

end RankAudit
