import MeasuredCount
import MeasuredReset
import tests.framework.KernelDeps

/-! Inspect the installed consumer bodies independently of the reader and exporter.
    The input DAG is beside each measured object. Require actual proof edges,
    not just the presence of a declaration name in a dependency list. -/

namespace RetainedAudit
open Lean Theseus.Framework Theseus.Framework.Revalidate

private structure Profile where
  owner : Name
  stem : String
  ns : Name
  program : Name
  current : Name
  premise : Name
  required : List Name
  changed : List Name

private def count : Profile :=
  ⟨`MeasuredCount, "count", `Count.Replay, `Pair.a, `Pair.editA, `Count.Replay.Ready,
    [`Count.Readable.compare, `Count.Cursor.advance, `Count.Replay.Miss.mk],
    [`Count.Counter.assign, `Count.Counter.read, `Count.Counter.target]⟩

private def reset : Profile :=
  ⟨`MeasuredReset, "reset", `OwnerReset.Replay, `Pair.b, `Pair.editB, `OwnerReset.Replay.inputs,
    [`OwnerReset.Nested.enter, `OwnerReset.Nested.body, `OwnerReset.Nested.teardown,
     `OwnerReset.Replay.Retained.mk],
    [`OwnerReset.Replace.revised, `OwnerReset.Replace.capture, `OwnerReset.Replace.dropSaved,
     `OwnerReset.Replace.assign, `OwnerReset.Replace.newExit]⟩

private def Profile.parent (p : Profile) := p.ns ++ `exchanged

private def owner (env : Environment) (n : Name) : CoreM Name := do
  let some i := env.getModuleIdxFor? n | throwError "missing module for {n}"
  return env.header.moduleNames[i.toNat]!

private def getApplication (e : Expr) (n : Name) (arity : Nat) : Except String (Array Expr) := do
  unless e.isAppOfArity n arity do throw s!"expected {n}/{arity}"
  return e.getAppArgs

private def select (e : Expr) (n : Name) (arity index : Nat) : Except String Expr := do
  let some a := (← getApplication e n arity)[index]? | throw "argument index"
  return a

private def lambdas (e : Expr) (k : Nat) : Except String Expr := do
  let mut e := e
  for _ in [:k] do
    let .lam _ _ b _ := e | throw "expected abstraction"
    e := b
  return e

private def checkCount (e : Expr) : Except String Unit := do
  let branches ← getApplication e ``dite 5
  let miss ← select (← lambdas branches[4]! 1) ``Eq.mpr 4 3
  let branch ← select miss ``And.intro 4 2
  let args ← getApplication branch `Count.Replay.Miss.branch 6
  unless args[2]!.equal (mkBVar 1) && args[3]!.equal (mkBVar 0) &&
      args[4]!.isConstOf `Pair.editA && args[5]!.isConstOf `Count.Replay.replacement do
    throw "detached miss"
  let hit ← select (← lambdas branches[3]! 1) ``Eq.mpr 4 3
  let .letE _ _ _ body _ := hit | throw "missing cursor"
  let seq ← select body ``And.intro 4 2
  let choose ← select seq `Count.sequence 9 7
  let .letE _ _ _ one _ ← select choose `Count.choose 11 10 | throw "missing counter"
  let assign ← select one `Count.scopeOne 6 5
  let a ← getApplication assign `Count.Counter.assign 17
  unless a[3]!.isConstOf `Pair.editA && a[10]!.equal (mkBVar 0) &&
      a[12]!.isAppOfArity `Count.Counter.target 7 && a[13]!.isAppOfArity `Count.Counter.read 8 do
    throw "detached assignment"

private def checkReset (e : Expr) : Except String Unit := do
  let halves ← getApplication e ``And.intro 4
  let retained ← getApplication halves[2]! `OwnerReset.Replay.Retained.apply 9
  unless retained[2]!.equal (mkBVar 0) && retained[3]!.isConstOf `Pair.editB &&
      retained[5]!.isConstOf `OwnerReset.Replay.edited &&
      retained[8]!.isAppOfArity `OwnerReset.Replay.destructor 3 do throw "detached cleanup"
  let rule ← lambdas halves[3]! 13
  let physical ← select rule `OwnerReset.Replace.liftReplacement 16 15
  let seq ← getApplication (← lambdas physical 1) `Theseus.Logic.Segment.trans 8
  let entry ← getApplication seq[6]! `OwnerReset.Replace.enter 18
  -- Only the changed entry's room argument uses a local arithmetic auxiliary.
  let contra ← select entry[17]! `Decidable.byContradiction 3 2
  unless (← lambdas contra 1).isAppOfArity `OwnerReset.Replay.exchanged._proof_1 3 do
    throw "unexpected arithmetic proof"
  let rewrite ← getApplication seq[7]! ``Eq.mpr 4
  let lift ← select rewrite[2]! ``id 2 1
  let revision ← select lift ``congrArg 6 5
  unless revision.isAppOfArity `OwnerReset.Replace.revised 10 do throw "old command"
  let mut remaining := rewrite[3]!
  for (n,k) in [(`OwnerReset.Replace.capture,10), (`OwnerReset.Replace.dropSaved,10),
                (`OwnerReset.Replace.assign,13)] do
    let link ← getApplication remaining `Theseus.Logic.Segment.trans 8
    let step ← getApplication link[6]! n k
    unless step[0]!.isConstOf `Pair.editB do throw "wrong program"
    remaining := link[7]!
  unless remaining.isAppOfArity `OwnerReset.Replace.newExit 7 do throw "missing exit"

private def Profile.args (p : Profile) := mkConst (p.ns ++ `Args)
private def Profile.world (p : Profile) (i : Nat) (program : Name) :=
  mkApp2 (mkConst (p.ns ++ `world)) (mkBVar i) (mkConst program)
private def Profile.prior (p : Profile) (i : Nat) := mkApp (mkConst (p.ns ++ `prior)) (mkBVar i)

private def Profile.localGoal (p : Profile) (i : Nat) :=
  mkApp5 (mkConst ``Plan.Checked) p.args (mkConst (p.ns ++ `plan)) (mkConst (p.ns ++ `law))
    (p.world i p.program) (p.prior i)

private def checkTail (p : Profile) (body : Expr) : Except String Unit := do
  -- Under a, evidence, file, accepted, old and current, exchange must use
  -- precisely those six binders in the roles dictated by its original signature.
  let call := mkAppN (mkConst ``Plan.Checked.exchange)
    #[p.args, mkConst (p.ns ++ `plan), mkConst (p.ns ++ `law), p.world 5 p.program,
      p.world 5 p.current, p.prior 5, mkConst (`ReceiptCases ++ Name.mkSimple p.stem),
      mkBVar 3, mkBVar 1, mkBVar 0, mkBVar 2, mkBVar 4]
  let .letE _ t v cases _ := body | throw "missing current evidence"
  unless t.isAppOfArity ``Plan.Matches 4 && v.isAppOfArity ``Plan.Matches.mk 8 do
    throw "not freshly matched"
  let mut proof := cases
  for scrutinee in [call, mkBVar 0, mkBVar 0] do
    let c ← getApplication proof ``And.casesOn 5
    unless c[3]!.equal scrutinee do throw "wrong exchange source"
    proof ← lambdas c[4]! 2
  let .letE _ _ restored out _ := proof | throw "missing result"
  let first ← getApplication out ``And.intro 4
  let second ← getApplication first[3]! ``And.intro 4
  unless restored.equal (mkBVar 0) && first[2]!.equal (mkBVar 6) &&
      second[3]!.equal (mkBVar 4) do throw "detached output"
  let payload := if p.owner == count.owner then mkConst (p.ns ++ `edited) else mkNatLit 3
  let head := p.ns ++ (if p.owner == count.owner then `Iteration else `Parent)
  unless second[0]!.equal (mkApp3 (mkConst head) (mkBVar 12) (mkConst p.current) payload) do
    throw "wrong payload type"
  if p.owner == count.owner then checkCount second[2]! else checkReset second[2]!

private def checkNode (p : Profile) (candidate node : Expr) : Except String Unit := do
  let .letE _ t v body true := node | throw "missing proper child"
  unless t.equal (p.localGoal 3) && v.equal (mkApp candidate (mkBVar 3)) do
    throw "different retained proof"
  checkTail p body

private def inspect (p : Profile) (candidate value : Expr) : Except String Unit := do
  let .lam _ dom (.lam _ hyp (.letE _ _ file (.letE _ _ accepted node true) false) _) _ :=
    value | throw "outer bindings"
  unless dom.equal p.args && hyp.equal (mkApp (mkConst p.premise) (mkBVar 0)) &&
      file.isAppOfArity ``File.mk 3 && accepted.isAppOfArity ``Plan.Accepted.mk 8 do
    throw "different context"
  checkNode p candidate node
  let .letE n t v body _ := node | throw "local binder"
  -- Keep the judgment, but remove the exported application by beta reduction.
  let reduced := candidate.bindingBody!.instantiate1 (mkBVar 3)
  let .error "different retained proof" := checkNode p candidate (.letE n t reduced body true)
    | throw "accepted beta-reduced substitute"
  -- Keep the original local binding intact but bypass it at the call site.
  let bypass := (body.instantiate1 v).liftLooseBVars 0 1
  let .error "wrong exchange source" := checkNode p candidate (.letE n t v bypass true)
    | throw "accepted an unused local proof"

private def audit (env : Environment) (p : Profile) : CoreM Unit := do
  unless (← owner env p.parent) == p.owner &&
      (env.header.moduleData.filter (·.constNames.contains p.parent)).size == 1 do
    throwError "ambiguous consumer"
  let some (.thmInfo installed) := env.checked.get.find? p.parent | throwError "not a theorem"
  let path := (← findOLean p.owner).withFileName (p.stem ++ ".dag.json")
  unless (← path.symlinkMetadata).type == .file do throwError "missing regular DAG"
  let bytes ← IO.FS.withFile path .read fun h => h.read 8388609
  let some wire := String.fromUTF8? bytes | throwError "invalid UTF-8"
  let candidate ← ofExcept (ProofData.decode wire)
  unless candidate.isLambda && candidate.bindingBody!.isAppOf ``Plan.Checked.mk &&
      !candidate.hasSorry do throwError "not an assembled local plan"
  let .ok inferred := Kernel.check env {} candidate | throwError "ill-typed local plan"
  unless Kernel.isDefEqGuarded env {} inferred (mkForall `a .default p.args (p.localGoal 0)) do
    throwError "different local judgment"
  ofExcept (inspect p candidate installed.value)
  let banned := [`Count.Replay.parent, `OwnerReset.Replay.parent, `Observers,
    `Count.Counter.increment, `OwnerReset.Replace.dropOld, ``File.parse, ``File.propose]
  let forbidden := banned ++ [count.parent, reset.parent, count.current, reset.current,
    ``Plan.Checked.exchange, ``Plan.Checked.revalidate] ++ count.changed.take 1 ++ reset.changed
  Theseus.Tests.checkPass env candidate.getUsedConstants.toList forbidden (p.program :: p.required)
  let aux := `OwnerReset.Replay.exchanged._proof_1
  if p.owner == reset.owner && (← owner env aux) != p.owner then throwError "foreign auxiliary"
  let other := if p.owner == count.owner then reset else count
  Theseus.Tests.checkPass env [p.parent] (other.parent :: other.current :: banned)
    (p.current :: ``Plan.Checked.exchange :: ``Plan.Checked.revalidate :: p.changed)
  IO.println (Json.mkObj [("parent", toJson p.parent), ("bytes", toJson bytes.size),
    ("module", toJson p.owner), ("expression", "exported lambda applied to #3"),
    ("sourceArgument", 8), ("rejected", toJson ["beta substitute", "unused binding"]),
    ("changedSibling", toJson p.changed)]).compress

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
run_meta do
  let env ← getEnv
  for mod in [`ReceiptCount, `ReceiptReset, `ReceiptExport, `MaintenanceTrace] do
    if env.header.moduleNames.contains mod then throwError "prior provider imported {mod}"
  for p in [count, reset] do audit env p

end RetainedAudit
