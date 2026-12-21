import PrefixPlan

/-! A separate replay arm with one kernel conversion per nonempty
    waiting suffix. All other cuts and ticket checks follow PrefixPlan. -/
namespace GroupedPrefix
open Theseus Framework Framework.Failure Framework.LifetimeComposition Composition
open scoped CoreLife.Validator
open Lean Elab Tactic

/-- Compare the full optional slots on the actual remaining ticket list.
No sorting, uniqueness or consecutiveness premise is needed. -/
theorem preserve {m mid : Memory} {xs : List RollbackTrace.Ticket}
    (same : xs.map (fun y => mid.blocks[y.addr.block]?) =
            xs.map (fun y => m.blocks[y.addr.block]?)) :
    ∀ y ∈ xs, mid.blocks[y.addr.block]? = m.blocks[y.addr.block]? :=
  List.map_inj_left.mp same

/-- Changing even one waiting slot precludes the grouped equality. -/
theorem changed {m mid : Memory} {xs : List RollbackTrace.Ticket}
    {x : RollbackTrace.Ticket} (mem : x ∈ xs)
    (diff : mid.blocks[x.addr.block]? ≠ m.blocks[x.addr.block]?) :
    xs.map (fun y => mid.blocks[y.addr.block]?) ≠
    xs.map (fun y => m.blocks[y.addr.block]?) :=
  fun same => diff (preserve same x mem)

elab "grouped_prefix_sweep " "[" blocks:num,* "]" "[" names:str,* "]" : tactic => do
  let addrs := blocks.getElems
  let dtors := names.getElems
  unless addrs.size == dtors.size do throwError "incomplete retirement ticket"
  for addr in addrs, dtor in dtors, i in [:addrs.size] do
    -- The empty case must typecheck against the actual suffix.
    let wait ← if i + 1 == addrs.size then
        `(tactic| exact fun _ mem => by cases mem)
      else
        `(tactic| (apply GroupedPrefix.preserve; lifetime_eq))
    evalTactic (← `(tactic| (
      apply Sweep.cons (x := ⟨⟨$addr,0⟩,0,$dtor⟩)
      case head => compose_leaf
      case waiting => $wait:tactic)))
  evalTactic (← `(tactic| (exact Sweep.nil; all_goals lifetime_eq)))

/-- Same three arrays and rollback discipline as prefix_plan. -/
elab "grouped_prefix_plan " "[" adopted:str,* "]" "[" blocks:num,* "]" "[" names:str,* "]" :
    tactic => withMainContext do
  let saved ← saveState
  try
    let siblings := (← getGoals).drop 1
    setGoals [← getMainGoal]
    let labels := adopted.getElems
    unless !labels.isEmpty && labels.size == blocks.getElems.size &&
        labels.size == names.getElems.size do throwError "incomplete prefix plan"
    evalTactic (← `(tactic| refine ⟨_,rfl,?_⟩))
    for label in labels do
      evalTactic (← `(tactic| (
        prefix_until_adoption
        apply Composition.publish (name := $label)
        case ty => rfl
        case owned => rfl
        case receiver => cpp_scope_eq
        case adopt => cpp_scope_eq
        case present => cpp_scope_eq
        case named => cpp_scope_eq)))
    evalTactic (← `(tactic| (
      prefix_until_adoption
      prefix_leaves
      apply Release.abort
      case broken => cpp_pending
      case nz => exact of_decide_eq_true rfl
      case debt => rfl
      case calls => grouped_prefix_sweep [$blocks,*] [$names,*]
      case root => lifetime_eq
      prefix_leaves
      compose_caught)))
    unless (← getGoals).isEmpty do throwError "incomplete prefix reconstruction"
    setGoals siblings
  catch ex =>
    saved.restore
    throw ex

end GroupedPrefix
