import Automatic
import OtherLoops
import ThreePaths
import tests.framework.PackageScope

/-! Check the contracts independently of the generated layouts and specs.
    Inspect the live constructor spine as well as the transitive proof
    dependencies. Each imported application is isolated from its peers. -/
namespace AuditInference

open Theseus Framework Framework.Buffer Framework.Buffer.Scalar Demo.Auto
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

open Lean Theseus.Tests

/-- In the generated lambda over xs, key and the current loop state, the
    bound indices are respectively 2, 1 and 0. Folds keep the objective on
    the prefix in a local cell. Searches constrain the whole-list result. -/
private def annotation (env : Environment) (ns : Name) (fold : Bool) : CoreM Unit := do
  let some (.defnInfo ann) := env.checked.get.find? (ns ++ `inferred)
    | throwError "expected transparent inference in {ns}"
  let .lam _ _ (.lam _ _ body _) _ := ann.value
    | throwError "expected a two-argument annotation in {ns}"
  unless body.isAppOfArity ``Scalar.Loop.mk 5 do throwError "missing loop fields in {ns}"
  let field := body.getAppArgs[if fold then 2 else 1]!
  let xs := if fold then mkApp3 (mkConst ``List.take [.zero]) (mkConst ``Int) (mkBVar 0) (mkBVar 2)
    else mkBVar 2
  let result := mkApp2 (mkConst (ns ++ `objective)) xs (mkBVar 1)
  unless field.isLambda && (field.bindingBody!.find? (· == result)).isSome do
    throwError "{ns} lost the objective at the expected loop field"

/-- Drop the outer context without ever searching let values for evidence.
    Count binders to identify the actual incoming view and key. -/
private def callback (e : Lean.Expr) : CoreM (Lean.Expr × Nat) := do
  let mut cur := e.consumeMData
  let mut depth := 0
  for _ in [:4] do
    unless cur.isLambda do throwError "expected a scalar implementation callback"
    cur := cur.bindingBody!.consumeMData
    depth := depth + 1
  while cur.isLet do
    cur := cur.letBody!.consumeMData
    depth := depth + 1
  for _ in [:4] do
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
  unless thm.type.isConstOf (ns ++ `spec) && proof.isAppOf ``Scalar.implement &&
      args.size ≥ 4 && args[args.size-4]!.isConstOf (ns ++ `selected) do
    throwError "{ns} bypassed selected implementation"
  let (start, depth) ← callback proof.appArg!
  let mut cur := start
  let mut seen := 0
  for _ in [:32] do
    if cur.isAppOf ``Run.loop then
      let inputs := cur.getAppArgs
      let ann := inputs[inputs.size-8]!.consumeMData
      unless seen == locals && ann.isAppOfArity (ns ++ `inferred) 2 &&
          ann.appArg! == mkBVar (depth-2) &&
          ann.appFn!.appArg! == mkApp (mkConst ``View.xs) (mkBVar (depth-1)) do
        throwError "{ns} loop must use its inferred annotation on the incoming view and key"
      let used := inputs[inputs.size-2]!.getUsedConstants
      for law in step do
        unless used.contains law do throwError "{ns} loop body did not reference {law}"
      unless inputs.back!.getUsedConstants.contains ``Run.returnInt do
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
  let mods := [`Automatic, `OtherLoops, `ThreePaths]
  checkScope env (mods ++ [`Program, `Variants, `Distinct])
  let blocked := [`Theseus.Library, `Theseus.Applications, `Theseus.initial_sound,
    `Theseus.run, `Theseus.outcomes, `Theseus.OutcomeOf, `Lean.ofReduceBool, `Lean.trustCompiler,
    `Demo.CountEqual, `Demo.LowerBound, `Demo.exampleMain, `First, ``Runs.write,
    ``Logic.Indexed.slice.update, `Theseus.Framework.Buffer.LoopSyntax]
  for (mod, inputs) in [(`Automatic, [`Theseus.Framework.ScalarInfer, `Program]),
      (`OtherLoops, [`Theseus.Framework.ScalarInfer, `Variants]),
      (`ThreePaths, [`Theseus.Framework.ScalarInfer, `Distinct]), (`Distinct, [`Theseus.Syntax]),
      (`Program, [`Theseus.Syntax]), (`Variants, [`Theseus.Syntax])] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {mod}"
    let imports := (env.header.moduleData[idx]!.imports.map (·.module)).toList
    unless imports.filter (· != `Init) == inputs do throwError "{mod} imports {imports}"
  checkParts env mods blocked []
  let common := [``Scalar.implement, ``Scalar.invoke, ``bindAll, ``Body.finish,
    ``Run.returnInt, ``Run.loop, ``Nat.strongRecOn, ``Run.localInt, ``layoutOf]
  let indexed := [``Reads.atIndex, ``Run.branch]
  let windows := [``partitionAt, ``halfDiff, ``Run.localWrite] ++ indexed
  let cases := [(`Demo.Auto.Count, 2, [``countBound], [``countStep, ``countPrefix, ``Run.increase] ++ indexed),
    (`Demo.Auto.Lower, 3, [``List.findIdx_le_length], windows),
    (`Demo.Auto.Below, 2, [``countPBound], [``countPStep, ``countPPrefix, ``Run.increase] ++ indexed),
    (`Demo.Auto.After, 3, [``List.findIdx_le_length], windows),
    (`Demo.Auto.Different, 2, [``countPBound], [``countPStep, ``countPPrefix, ``Run.increase] ++ indexed),
    (`Demo.Auto.Length, 1, [], [``Run.increase])]
  for (ns, locals, bound, step) in cases do
    let first := [`Demo.Auto.Count, `Demo.Auto.Lower].contains ns
    let third := ns == `Demo.Auto.Different
    let mod := if first then `Automatic else if third then `ThreePaths else `OtherLoops
    let prog := if first then ``Demo.program else if third then ``Demo.Distinct.program else ``Demo.Variants.program
    let other := [``Demo.program, ``Demo.Variants.program, ``Demo.Distinct.program].erase prog
    let names := [`layout, `selected, `objective, `spec, `inferred, `allowed, `correct].map (ns ++ ·)
    for name in names do
      let some idx := env.getModuleIdxFor? name | throwError "missing {name}"
      unless env.header.moduleNames[idx.toNat]! == mod do throwError "wrong module for {name}"
      unless name == ns ++ `correct do
        let some (.defnInfo _) := env.checked.get.find? name | throwError "expected definition {name}"
    let siblings := (cases.map Prod.fst).erase ns
    let excluded := if ns == `Demo.Auto.Length then indexed ++ [``countPStep, ``halfDiff, ``partitionAt] else []
    let root := ns ++ `correct
    annotation env ns ([`Demo.Auto.Count, `Demo.Auto.Below, `Demo.Auto.Different].contains ns)
    spine env ns locals step
    checkPass env [root] (other ++ blocked ++ siblings ++ excluded) (prog :: names ++ bound ++ step ++ common)
    let axioms ← collectAxioms root
    let approved := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.size == approved.length && approved.all axioms.contains do
      throwError "{root} unexpected axioms {axioms}"
    logInfo m!"{root} checked live inferred loop, dependencies and axioms {axioms}"

end AuditInference
