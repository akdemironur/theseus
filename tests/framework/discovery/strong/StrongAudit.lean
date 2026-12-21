import StrongCount
import StrongLower
import StrongBelow
import StrongAfter
import StrongLength
import StrongDifferent
import StrongGap
import StrongClassify
import StrongReload
import tests.framework.PackageScope

/-! Check independent applications of the original scalar contract and
    follow the actual call and loop proofs in each checked declaration. -/
namespace StrongAudit
open Theseus Framework Framework.Buffer Framework.Buffer.Scalar Direct
set_option maxRecDepth 8192

example : Contract (α := Int) Demo.program "_Z11count_equalPKiii"
    (layoutOf Count.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 5)
    (fun xs k => xs.count k) := Count.correct

example : Contract (α := Int) Demo.program "_Z11lower_boundPKiii"
    (layoutOf Lower.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)) (fun _ => 6)
    (fun xs k => xs.findIdx (fun x => decide (k ≤ x))) := Lower.correct

example : Contract (α := Int) Demo.Variants.program "_Z5belowiPKii"
    (layoutOf Below.selected fun a n x => [.int x, .ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 5)
    (fun xs k => xs.countP (fun x => decide (x < k))) := Below.correct

example : Contract (α := Int) Demo.Variants.program "_Z5afteriiPKi"
    (layoutOf After.selected fun a n x => [.int n, .int x, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)) (fun _ => 6)
    (fun xs k => xs.findIdx (fun x => decide (k < x))) := After.correct

example : Contract (α := Int) Demo.Variants.program "_Z11length_onlyPKiii"
    (layoutOf Length.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 4)
    (fun xs _ => xs.length) := Length.correct

example : Contract (α := Int) Demo.Distinct.program "_Z14different_fromiiPKi"
    (layoutOf Different.selected fun a n x => [.int x, .int n, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 5)
    (fun xs k => xs.countP (fun x => decide (x ≠ k))) := Different.correct

example : Contract (α := Int) Examples.program "_Z9close_gapPii"
    (layoutOf Gap.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 4)
    (fun _ _ => 0) := Gap.correct

example : Contract (α := Int) Examples.program "_Z8classifyPiii"
    (layoutOf Classify.selected fun a n k => [.ptr a, .int n, .int k])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 6)
    (fun xs _ => xs.length) := Classify.correct

example : Contract (α := Int) Examples.program "_Z9countdownPii"
    (layoutOf Reload.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 4)
    (fun _ _ => 0) := Reload.correct

open Lean Theseus.Tests

/-- Drop the outer context without ever searching let values for evidence.
    Count binders to identify the actual incoming view and key. -/
private def callback (e : Lean.Expr) : CoreM (Lean.Expr × Nat) := do
  let mut cur := e.consumeMData
  let mut depth := 0
  for _ in [:4] do
    unless cur.isLambda do throwError "expected a scalar implementation callback"
    cur := cur.bindingBody!.headBeta.consumeMData
    depth := depth + 1
  while cur.isLet do
    cur := cur.letBody!.consumeMData
    depth := depth + 1
  for _ in [:3] do
    unless cur.isAppOf ``And.intro do throwError "expected implementation obligations"
    cur := cur.appArg!.consumeMData
  return (cur, depth)

/-- Follow only proof-producing arguments, through the declared locals
    to the loop. A matching constant hidden in a dead let is insufficient. -/
private def spine (env : Environment) (ns : Name) (locals : Nat) (step : List Name) : CoreM Unit := do
  let some (.thmInfo thm) := env.checked.get.find? (ns ++ `correct)
    | throwError "missing theorem in {ns}"
  let proof := thm.value.consumeMData
  let args := proof.getAppArgs
  unless thm.type.isConstOf (ns ++ `spec) && proof.isAppOf ``Scalar.implementChecked &&
      args.size ≥ 4 && args[args.size-4]!.isConstOf (ns ++ `selected) do
    throwError "{ns} bypassed selected implementation"
  let (start, depth) ← callback proof.appArg!
  let mut cur := start
  let mut seen := 0
  for _ in [:32] do
    if cur.isAppOf ``Run.discover then
      let inputs := cur.getAppArgs
      let ann := inputs[inputs.size-8]!.consumeMData
      unless seen == locals && ann.isAppOfArity (ns ++ `inferred) 2 &&
          ann.appArg! == mkBVar (depth-2) &&
          ann.appFn!.appArg! == mkApp (mkConst ``View.xs) (mkBVar (depth-1)) do
        throwError "{ns} loop must use its inferred annotation on the incoming view and key"
      let used := inputs[inputs.size-2]!.getUsedConstants
      for law in step do
        unless used.contains law do throwError "{ns} loop body did not reference {law}"
      unless inputs.back!.getUsedConstants.contains ``Run.returnChecked do
        throwError "{ns} loop exit did not return the scalar"
      return
    if cur.isAppOf ``Run.localInt then seen := seen + 1
    else unless cur.isAppOf ``Run.sequence do
      throwError "{ns} unexpected step before loop {cur.getAppFn.constName?}"
    cur := cur.appArg!.consumeMData
  throwError "{ns} missing loop"

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let providers := [`StrongCount, `StrongLower, `StrongBelow, `StrongAfter, `StrongLength, `StrongDifferent, `StrongGap, `StrongClassify, `StrongReload]
  let tools := [`StrongLoop, `StrongCall, `StrongSteps, `StrongRender, `StrongDiscover]
  let sources := [`Program, `Variants, `Distinct, `Development]
  checkScope env (tools ++ providers ++ sources)
  for m in env.header.moduleNames do
    if [`Theseus.Framework.ScalarInfer, `Theseus.Framework.ScalarFlow].contains m then
      throwError "unexpected template engine {m}"
  let blocked := [`Theseus.Library, `Theseus.Applications, `Theseus.initial_sound,
    `Theseus.run, `Theseus.outcomes, `Theseus.OutcomeOf, `Lean.ofReduceBool, `Lean.trustCompiler,
    `Demo.Auto, `Demo.CountEqual, `Demo.LowerBound, `Demo.exampleMain, ``Runs, ``Mutable.Contract,
    ``Scalar.implement, ``Run.loop, ``Logic.Indexed.slice.update]
  let common := [``Scalar.implementChecked, ``Scalar.invoke, ``bindAll, ``Body.finish,
    ``CheckedBody.weaken, ``Run.returnChecked, ``Run.discover, ``Run.localInt, ``layoutOf]
  let indexed := [``Reads.atIndex, ``Scalar.atCell, ``Run.branch]
  let cuts := [``Discovery.diffQuotient, ``Discovery.cutAlign, ``Run.localWrite] ++ indexed
  let cases := [
    (`Direct.Count, ``Demo.program, 2, [``Run.increase, ``Mutable.take_succ_cell] ++ indexed),
    (`Direct.Lower, ``Demo.program, 3, cuts),
    (`Direct.Below, ``Demo.Variants.program, 2, [``Run.increase] ++ indexed),
    (`Direct.After, ``Demo.Variants.program, 3, cuts),
    (`Direct.Length, ``Demo.Variants.program, 1, [``Run.increase]),
    (`Direct.Different, ``Demo.Distinct.program, 2, [``Run.increase] ++ indexed),
    (`Direct.Gap, ``Examples.program, 2, [``Run.decrease, ``Run.increase] ++ indexed),
    (`Direct.Classify, ``Examples.program, 3, [``Run.decrease, ``Run.increase] ++ indexed),
    (`Direct.Reload, ``Examples.program, 2, [``Run.decrease, ``Run.localWrite, ``Run.branch])]
  checkParts env providers blocked []
  for (ns,program,locals,laws) in cases do
    let rank := if ns == `Direct.Reload then ``Discovery.lexRank else ``Discovery.natRank
    spine env ns locals (rank :: laws)
    let root := ns ++ `correct
    let other := (cases.map Prod.fst).erase ns
    let names := [`selected, `inferred, `answer, `layout, `allowed].map (ns ++ ·)
    checkPass env [root] (blocked ++ other) (program :: rank :: names ++ laws ++ common)
    let axioms ← collectAxioms root
    let approved := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.size == approved.length && approved.all axioms.contains do
      throwError "{root} unexpected axioms {axioms}"
    logInfo m!"{root} checked {rank}, scalar call, loop and assumptions {axioms}"

end StrongAudit
