import ProtocolCompare
import ProtocolPaths

/-! Local proof accounting for the public comparison. Count expanded
    expression occurrences in the checked values. For counters include
    all reachable declarations in the counter namespace once per arm.
    This is not a time, memory or complete import cost measurement. -/
namespace ProtocolCheck.Measure
open Lean Theseus Framework Library.Concurrent

private def nodes (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr Nat) Nat := do
    if let some n := (← get)[e]? then return n
    let n ← match e with
      | .app f a => do return 1 + (← nodes f) + (← nodes a)
      | .lam _ t b _ | .forallE _ t b _ => do return 1 + (← nodes t) + (← nodes b)
      | .letE _ t v b _ => do return 1 + (← nodes t) + (← nodes v) + (← nodes b)
      | .mdata _ t | .proj _ _ t => do return 1 + (← nodes t)
      | _ => pure 1
    modify (·.insert e n)
    return n

private def measure (env : Environment) (root : Name) (scope : Name) : CoreM Unit := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut expanded : Nat := 0
  let mut decls : Nat := 0
  let mut localValue : Nat := 0
  while let name :: tail := todo do
    todo := tail
    if seen.contains name || (name != root && !scope.isPrefixOf name) then continue
    seen := seen.insert name
    let some info := env.checked.get.find? name | throwError "missing {name}"
    todo := info.type.getUsedConstants.toList ++ todo
    let some value := info.value? (allowOpaque:=true) | continue
    let size := ((nodes value).run {}).1
    if name == root then localValue := size
    decls := decls + 1
    expanded := expanded + size
    todo := value.getUsedConstants.toList ++ todo
  logInfo m!"{root} body={localValue} scoped={scope} declarations={decls} expanded={expanded}"

set_option maxHeartbeats 3500000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for root in [``Compare.explicit,``Compare.generated] do
    measure env root `Theseus.Framework.Protocol.Counters
  for root in [``Scoped.linear,``FIFO.preserves,``Invariant.step,``Protocol.Plan.step,``Protocol.issue] do
    measure env root root

end ProtocolCheck.Measure
