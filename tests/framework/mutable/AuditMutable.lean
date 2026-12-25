import Flag
import Reverse
import Partition
import Remove
import Fill
import Frame
import tests.framework.PackageScope

/-! Independent public contract checks plus a structural audit of the
    selected implementation, loop annotation, writes and return rules. -/
namespace AuditMutable

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Demo.Transfer
set_option maxRecDepth 8192

example : Mutable.Contract Demo.Flag.program "_Z10dutch_flagPii"
    (Scalar.layoutOf Demo.Flag.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2)) 6
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)) :=
  Demo.Flag.correct

example : Mutable.Contract Demo.Transfer.program "_Z7reversePii"
    (Scalar.layoutOf Reverse.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ a = xs.reverse) :=
  Reverse.correct

example : Mutable.Contract Demo.Transfer.program "_Z9partitionPiii"
    (Scalar.layoutOf Partition.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧
      a.Perm xs ∧ Each a (fun j x => (j < r → x < k) ∧ (r ≤ j → k ≤ x))) :=
  Partition.correct

example : Mutable.Contract Demo.Transfer.program "_Z9remove_ifPiii"
    (Scalar.layoutOf Remove.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ ∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
      a.take w = xs.filter (fun x => decide (x ≠ k)) ∧ Each a (fun j x => w ≤ j → x = cell xs j)) :=
  Remove.correct

example : Mutable.Contract Demo.Transfer.program "_Z10fill_countPiii"
    (Scalar.layoutOf Fill.selected fun a n x => [.ptr a, .int n, .int x])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .num (min xs.length k.toNat) ∧
      Each a (fun j x => x = j)) :=
  Fill.correct

example : Mutable.Contract Demo.Frame.program "_Z5stampiPii"
    (Scalar.layoutOf Demo.Frame.selected fun a n x => [.int x, .ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside (fun _ limit j => (j : Int) < limit) xs k a ∧
      v = .unit ∧ Each a (fun j x => (j : Int) < k → x = j)) :=
  Demo.Frame.correct

open Lean Theseus.Tests

private def value (env : Environment) (name : Name) : CoreM Lean.Expr := do
  let some (.defnInfo info) := env.checked.get.find? name | throwError "expected definition {name}"
  return info.value.consumeMData

/-- The selected definition must come from the concrete program. Check the
    original command's invariant and measure are applied to the same array
    and coordinates. In the three nested lambdas xs, key and s are #2,#1,#0. -/
private def annotation (env : Environment) (ns prog : Name) (locals : Nat) : CoreM Unit := do
  let selected ← value env (ns ++ `selected)
  unless selected.isAppOf ``Framework.checked && selected.appFn!.appArg!.isAppOfArity ``definition 2 &&
      selected.appFn!.appArg!.appFn!.appArg!.isConstOf prog do
    throwError "{ns} did not select from {prog}"
  let .lam _ _ (.lam _ _ body _) _ ← value env (ns ++ `inferred)
    | throwError "{ns} missing array and key"
  unless body.isAppOfArity ``Buffer.Loop.mk 6 do throwError "{ns} missing loop fields"
  let args := body.getAppArgs
  let valid := args[1]!.bindingBody!
  let data := args[4]!.bindingBody!
  let rank := args[5]!.bindingBody!
  unless valid.isAppOf ``And && valid.appArg!.isAppOf ``And &&
      data.isAppOf ``Prod.fst && data.appArg! == mkBVar 0 do
    throwError "{ns} expected length, frame and invariant over the current contents"
  let frame := valid.appArg!.appFn!.appArg!
  let inv := valid.appArg!.appArg!
  let shared := #[mkBVar 2, mkBVar 1, data]
  unless frame.isAppOfArity ``outside 4 && frame.getAppArgs == #[mkConst (ns ++ `writes)] ++ shared &&
      inv.isAppOfArity (ns ++ `inv) (locals+3) && inv.getAppArgs.extract 0 3 == shared &&
      rank.isAppOf (ns ++ `measure) && rank.getAppArgs == inv.getAppArgs do
    throwError "{ns} mismatched frame, invariant or rank arguments"

private def requireIn (ns : Name) (part : String) (e : Lean.Expr) (laws : List Name) : CoreM Unit := do
  let used := e.getUsedConstants
  for law in laws do
    unless used.contains law do throwError "{ns} missing {law} in {part}"

/-- Mark outer binders only for structural inspection. The permission must
    mention the entry contents and key, including beneath branch binders.
    Count distinct applications in the proof DAG, not runtime executions. -/
private def permissions (ns : Name) (body : Lean.Expr) (depth count : Nat) : CoreM Unit := do
  if body.getUsedConstants.contains ``Runs.write then throwError "{ns} bypassed checkedWrite"
  let markers := (Array.range depth).map (fun i => mkFVar ⟨.num `input i⟩)
  let expected := mkApp2 (mkConst (ns ++ `writes)) markers[1]! markers[2]!
  let found ← IO.mkRef 0
  (body.instantiateRev markers).forEach fun e => do
    if e.isAppOfArity ``checkedWrite 24 then
      unless e.getAppArgs[16]! == expected do throwError "{ns} changed write permission"
      found.modify (· + 1)
  unless (← found.get) == count do
    throwError "{ns} expected {count} checked writes, found {← found.get}"

/-- Follow only the implementing proof's checked body past its parameters,
    premises and declarations. A dead let containing a loop cannot qualify. -/
private def spine (env : Environment) (ns : Name) (locals count : Nat)
    (step finish : List Name) : CoreM Unit := do
  let some (.thmInfo thm) := env.checked.get.find? (ns ++ `correct)
    | throwError "missing theorem in {ns}"
  let proof := thm.value.consumeMData
  unless thm.type.isConstOf (ns ++ `spec) && proof.isAppOf ``Mutable.implement &&
      proof.getAppArgs.any (·.isConstOf (ns ++ `selected)) do
    throwError "{ns} bypassed selected implementation"
  let mut cur := proof.appArg!.consumeMData
  let mut depth := 0
  for _ in [:6] do
    unless cur.isLambda do throwError "{ns} expected a mutable implementation callback"
    cur := cur.bindingBody!.consumeMData
    depth := depth + 1
  while cur.isLet do
    cur := cur.letBody!.consumeMData
    depth := depth + 1
  for _ in [:3] do
    unless cur.isAppOf ``And.intro do throwError "{ns} expected implementation obligations"
    cur := cur.appArg!.consumeMData
  let mut seen := 0
  for _ in [:32] do
    if cur.isAppOf ``Runs.annotate then
      let inputs := cur.getAppArgs
      let ann := inputs[inputs.size-9]!.consumeMData
      unless seen == locals && ann.isAppOfArity (ns ++ `inferred) 2 &&
          ann.appFn!.appArg! == mkBVar (depth-2) && ann.appArg! == mkBVar (depth-3) do
        throwError "{ns} expected its inferred loop on the incoming array and key"
      requireIn ns "guard" inputs[inputs.size-3]! [``Read.localVar, ``Read.binary]
      requireIn ns "loop body" inputs[inputs.size-2]! step
      permissions ns inputs[inputs.size-2]! depth count
      requireIn ns "loop exit" inputs.back! finish
      return
    if cur.isAppOf ``Runs.localInt then seen := seen + 1
    else unless cur.isAppOf ``Runs.sequence do
      throwError "{ns} unexpected instruction before the loop {cur.getAppFn.constName?}"
    cur := cur.appArg!.consumeMData
  throwError "{ns} missing loop"

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let apps := [`Flag, `Reverse, `Partition, `Remove, `Fill, `Frame]
  let programs := [`FlagProgram, `TransferProgram, `FrameProgram]
  checkScope env (apps ++ programs)
  for mod in apps ++ programs do
    let data := if mod == `Flag then `FlagProgram else if mod == `Frame then `FrameProgram else `TransferProgram
    let inputs := if programs.contains mod then [`Theseus.Syntax] else [`Theseus.Framework.MutableInfer, data]
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {mod}"
    let imports := (env.header.moduleData[idx]!.imports.map (·.module)).toList
    unless imports.filter (· != `Init) == inputs do throwError "{mod} imports {imports}"
    for decl in env.header.moduleData[idx]!.constants do
      if let some term := decl.value? (allowOpaque := true) then
        if term.getUsedConstants.contains ``Runs.write then
          throwError "{decl.name} uses the raw write rule"
  for mod in [`Theseus.Framework.PureHints, `Theseus.Framework.SeparationHints,
      `Theseus.Framework.ScalarInfer, `Theseus.Framework.InvokePlan] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  let blocked := [`Theseus.Library, `Theseus.Applications, `Theseus.run, `Theseus.initial_sound,
    `Theseus.outcomes, `Theseus.OutcomeOf, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
    `Theseus.Framework.Pure.Hints, `Theseus.Framework.Separation.Hints, `Theseus.Framework.Buffer.Mutable.Flow,
    `Theseus.Framework.Buffer.LoopSyntax, ``Scalar.implement, ``Buffer.implement, ``Scalar.Run.loop]
  checkParts env apps blocked []
  let common := [``Framework.definition, ``Framework.checked, ``Scalar.layoutOf, ``Mutable.implement,
    ``wp_call_args, ``call_args_order, ``Mutable.invoke, ``Scalar.bindAll, ``Mutable.Body.finish,
    ``Runs.annotate, ``Runs.loop, ``Nat.strongRecOn, ``Runs.localInt, ``Frame.restore, ``Frame.visible,
    ``Frame.write, ``Logic.Indexed.slice.update, ``Holds.values, ``Within, ``Runs.write]
  let steps := [``checkedWrite, ``Runs.increase, ``cell_eq]
  let swap := [``Runs.localWrite, ``exchange]
  let int := [``Mutable.Runs.returnInt, ``Read.localVar]
  let unit := [``Mutable.Runs.returnVoid]
  let cases := [
    (`Demo.Flag, 4, 4, swap ++ [``Runs.branch, ``Runs.decrease], unit ++ [``pairwise]),
    (`Demo.Transfer.Reverse, 3, 2, swap ++ [``Runs.decrease], unit ++ [``cell_ext, ``cell_reverse]),
    (`Demo.Transfer.Partition, 3, 2, swap ++ [``Runs.branch], int),
    (`Demo.Transfer.Remove, 2, 1, [``Runs.branch, ``filter_take_succ, ``take_set_append], int),
    (`Demo.Transfer.Fill, 2, 1, [``Runs.branch], int),
    (`Demo.Frame, 1, 1, [``Runs.branch], unit)]
  for (ns, locals, count, step, finish) in cases do
    let mod := Name.mkSimple ns.getString!
    let prog := if mod == `Flag then ``Demo.Flag.program else if mod == `Frame then ``Demo.Frame.program else ``Demo.Transfer.program
    let other := [``Demo.Transfer.program, ``Demo.Flag.program, ``Demo.Frame.program].erase prog
    let names := [`layout, `selected, `allowed, `writes, `result, `spec, `inv, `measure, `inferred, `correct].map (ns ++ ·)
    for name in names do
      let some idx := env.getModuleIdxFor? name | throwError "missing {name}"
      unless env.header.moduleNames[idx.toNat]! == mod do throwError "wrong module for {name}"
      unless name == ns ++ `correct do discard (value env name)
    let siblings := (cases.map Prod.fst).erase ns
    let rejected := if finish.contains ``Mutable.Runs.returnInt then unit else [``Mutable.Runs.returnInt]
    let required := if step.contains ``exchange then [``perm_exchange] else []
    let root := ns ++ `correct
    annotation env ns prog locals
    let reads := if mod == `Frame then [] else [``Read.atIndex]
    spine env ns locals count (steps ++ step ++ reads) finish
    checkPass env [root] (other ++ siblings ++ blocked ++ rejected)
      (prog :: names ++ common ++ steps ++ step ++ finish ++ required ++ reads)
    let axioms ← collectAxioms root
    let approved := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.size == approved.length && approved.all axioms.contains do
      throwError "{root} unexpected axioms {axioms}"
    logInfo s!"{root} checked live mutable loop, dependencies and axioms {axioms.toList}"

end AuditMutable
