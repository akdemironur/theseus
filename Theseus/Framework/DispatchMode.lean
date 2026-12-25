import Theseus.Framework.Dispatch
import Theseus.Framework.Recurrence
import Lean

/-!
Opt-in after source or resource steps. The tactic sees only the target,
its dependencies and the named local propositions. Each candidate gets
a fresh temporary goal. The order is increasing rule cost, with no mutable
registry. Successful proofs must check in the kernel before assignment.
Failure restores the original state, including siblings and assignments.

The small rule graph is acyclic. Structural rules end in a closed theorem
or explicit side premises. Arithmetic cleanup runs only at a leaf. No rule
recursively invokes dispatch. The only saturation trigger in the support
law is supportCons. The polynomial fallback has no theorem triggers.
-/
namespace Theseus.Framework.Dispatch
open Lean Meta Elab Tactic Integral

inductive Kind where
  | map | array | location | projection | region | split | permutation | list
  | offset | conversion | signed | recurrence | arithmetic | integer
  deriving Repr, DecidableEq

inductive Route where
  | hit | miss | address | sameBlock | otherBlock | base | position | union | disjoint
  | permutation | list | offset | wrap | cast | range | recurrence
  | linear | nonnegative | product | polynomial
  deriving Repr, DecidableEq

def routes : Kind → List Route
  | .map => [.hit,.miss]
  | .location => [.address]
  | .array => [.sameBlock,.otherBlock]
  | .projection => [.base,.position]
  | .region => [.union]
  | .split => [.disjoint]
  | .permutation => [.permutation]
  | .list => [.list]
  | .offset => [.offset,.wrap]
  | .conversion => [.cast]
  | .signed => [.range]
  | .recurrence => [.recurrence]
  | .arithmetic => [.linear]
  | .integer => [.linear,.nonnegative,.product,.polynomial]

private def rank : Route → Nat
  | .miss | .otherBlock | .position | .wrap | .nonnegative => 2
  | .product => 3
  | .polynomial => 4
  | _ => 1

def ordered (plan : List Route) := plan.length ≤ 4 ∧
  (plan.map rank).Pairwise (· < ·)

theorem bounded (k : Kind) : ordered (routes k) := by
  cases k <;> unfold ordered <;> decide

private def number (e : Lean.Expr) := e.isConstOf ``Nat || e.isConstOf ``Int

def kindOf (e : Lean.Expr) : Option Kind := do
  if e.isAppOf ``disjoint then return .split
  if e.isAppOf ``List.Perm then return .permutation
  if e.isAppOf ``Logic.Fits || e.isAppOf ``Width.Safe || e.isAppOf ``Width.Representable then
    return .signed
  if e.isAppOf ``LE.le || e.isAppOf ``LT.lt then
    let some ty := e.getAppArgs[0]? | none
    guard (number ty)
    return if ty.isConstOf ``Int then .integer else .arithmetic
  let some (ty,lhs,_) := e.eq? | none
  if lhs.isAppOf ``union then return .region
  if lhs.isAppOf ``Value.loc then return .location
  if lhs.isAppOf ``Std.TreeMap.getD && ty.isConstOf ``Value then return .map
  if lhs.isAppOf ``GetElem?.getElem? && ty.isAppOf ``Option then return .array
  if ty.isAppOf ``List then return .list
  if !number ty then none
  if lhs.isAppOf ``Addr.block || lhs.isAppOf ``Addr.index then return .projection
  if lhs.isAppOf ``HMod.hMod then return .offset
  if lhs.isAppOf ``Width.image then return .conversion
  if lhs.isAppOf ``Recurrence.Point.y &&
      lhs.appArg!.isAppOf ``Recurrence.Pair.step then return .recurrence
  return if ty.isConstOf ``Int then .integer else .arithmetic

/-- Reject custom dictionaries even if their printed operator is identical.
Other dictionaries are checked by the exact typed rule being applied. -/
private def standard (e : Lean.Expr) : Bool := Id.run do
  if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 then
    let d := e.getAppArgs[1]!
    return [``instLENat,``instLTNat,``Int.instLEInt,``Int.instLTInt].any d.isConstOf
  for (op,dictionary,nat,int) in
      [(``HAdd.hAdd,``instHAdd,``instAddNat,``Int.instAdd),
       (``HSub.hSub,``instHSub,``instSubNat,``Int.instSub),
       (``HMul.hMul,``instHMul,``instMulNat,``Int.instMul),
       (``HMod.hMod,``instHMod,``Nat.instMod,``Int.instMod)] do
    if e.isAppOfArity op 6 then
      let d := e.getAppArgs[3]!
      return d.isAppOfArity dictionary 2 && (d.appArg!.isConstOf nat || d.appArg!.isConstOf int)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let d := e.getAppArgs[3]!
    return d.isAppOfArity ``instHAppendOfAppend 2 && d.appArg!.isAppOf ``List.instAppend
  return true

/-- Count each n-ary application once, including its dictionary arguments.
Visit occurrences, not unique pointers. The work list also bounds traversal
of shared subterms that would expand exponentially. -/
def volume : Nat → List Lean.Expr → Option Nat
  | _, [] => some 0
  | 0, _::_ => none
  | n+1, e::rest =>
    let more := match e with
      | .app .. => e.getAppArgs.toList ++ rest
      | .mdata _ a | .proj _ _ a => a::rest
      | .letE _ d v b _ => d::v::b::rest
      | .lam _ d b _ | .forallE _ d b _ => d::b::rest
      | _ => rest
    (volume n more).map Nat.succ

private def inspect (e : Lean.Expr) : MetaM Nat := do
  if e.hasMVar || e.hasLooseBVars || e.approxDepth > 128 then
    throwError "open or oversized pure input"
  let some size := volume 128 [e] | throwError "pure term exceeds the node budget"
  e.forEach fun sub => do
    if !standard sub then throwError "unexpected pure operator instance"
    if [``Memory.write,``Memory.load,``Logic.Eval,``Logic.Indexed.Rule,``Step].any sub.isConstOf then
      throwError "effectful input outside the pure language"
  return size

private def action : Route → TacticM Syntax
  | .address => `(tactic| (apply location <;> assumption))
  | .hit => `(tactic| exact readOwn)
  | .miss => `(tactic| (apply readOther; assumption))
  | .sameBlock => `(tactic| (apply commit; assumption))
  | .otherBlock => `(tactic| (apply outside; assumption))
  | .base => `(tactic| exact block _ _)
  | .position => `(tactic| exact index _ _)
  | .union => `(tactic| exact exchange)
  | .disjoint => `(tactic| (apply independent <;> assumption))
  | .permutation => `(tactic| exact permutation)
  | .list => `(tactic| exact turn)
  | .offset => `(tactic| (apply offset; assumption))
  | .wrap => `(tactic| (apply oneTurn <;> omega))
  | .cast => `(tactic| (
      apply Width.prove
      all_goals
        simp (config := {maxSteps := 64}) only [Width.image,Width.modulus,Width.result,Width.Representable,Logic.Fits] at *
        first | omega | (split <;> omega)))
  | .range => `(tactic| (
      simp (config := {maxSteps := 64}) only [Width.Safe,Width.Representable,Logic.Fits] at *
      omega))
  | .recurrence => `(tactic| exact Recurrence.Pair.normalize _ _)
  | .linear => `(tactic| omega)
  | .nonnegative => `(tactic| (apply Int.mul_nonneg <;> omega))
  | .product => `(tactic| (apply Int.mul_le_mul <;> omega))
  | .polynomial => `(tactic| grind (instances := 8) (branches := 8) (gen := 2) only)

private def solve (ids : Array Syntax) : TacticM Unit := withMainContext do
  let original ← getMainGoal
  let target ← instantiateMVars (← original.getType)
  let some kind := kindOf target | throwError "unsupported pure target"
  let mut count ← inspect target
  let mut assumptions := #[]
  let mut types := #[]
  for id in ids do
    let f ← getFVarId id
    let t ← instantiateMVars (← f.getType)
    unless ← isProp t do throwError "expected a local proposition"
    count := count + (← inspect t)
    assumptions := assumptions.push (mkFVar f)
    types := types.push t
  if count > 128 then throwError "pure context too large"
  -- Abstract the proofs, not their derivations. In particular a let-bound
  -- inequality calculated from a Slot does not expose the entire Slot.
  let mut query := target
  for ty in types.reverse do query ← mkArrow ty query
  let used := Lean.collectFVars {} query
  let (locals,insts,vars) ← removeUnused (← getLCtx).getFVars (← used.addDependencies)
  for x in vars do
    if ← isProp (← inferType x) then
      throwError "undeclared proof dependency {x}"
  let mut attempted := #[]
  let mut failure := ""
  for route in routes kind do
    let saved ← Tactic.saveState
    attempted := attempted.push (reprStr route)
    try
      let result ← withLCtx locals insts do
        let temp ← mkFreshExprSyntheticOpaqueMVar query
        let (_,body) ← temp.mvarId!.introN assumptions.size
        let rest ← withoutRecover <| evalTacticAt (← action route) body
        unless rest.isEmpty do throwError "pure premise left open"
        let proof ← instantiateMVars temp
        if proof.hasMVar then throwError "unresolved pure proof"
        checkWithKernel proof
        unless ← isDefEq query (← inferType proof) do throwError "wrong pure proof type"
        pure proof
      let applied := mkAppN result assumptions
      unless ← isDefEq target (← inferType applied) do throwError "bad pure instantiation"
      original.assign applied
      replaceMainGoal []
      let trace := Json.mkObj [
        ("declaration",toJson ((← Term.getDeclName?).map Name.toString)),
        ("kind",toJson (reprStr kind)), ("nodes",toJson count),
        ("inputs",toJson ids.size), ("rank",toJson (rank route)),
        ("attempts",toJson attempted)]
      logInfo m!"pure {trace.compress}"
      return
    catch ex =>
      saved.restore true
      if ex.isInterrupt then throw ex
      failure := (← ex.toMessageData.toString).take 400 |>.toString
  throwError "unresolved pure goal {repr kind}, attempted {attempted}: {failure}"

elab "cpp_pure" "[" ids:ident,* "]" : tactic => do
  let saved ← Tactic.saveState
  try solve (ids.getElems.map (·.raw))
  catch ex =>
    saved.restore true
    throw ex

end Theseus.Framework.Dispatch
