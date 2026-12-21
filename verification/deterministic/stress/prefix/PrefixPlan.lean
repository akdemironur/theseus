import CompositionMode

/-! Replay a single failed constructor body. A recipe records adopted
    class names and the ordered destructor tickets of fresh members.
    It contains no proof terms or choices of a handler result. -/
namespace PrefixPlan
open Theseus Framework Framework.Failure Framework.LifetimeComposition Composition
open scoped CoreLife.Validator
open Lean Elab Tactic

-- Stop at each publication. An omitted entry must not be filled by
-- the general construction tactic.
macro "prefix_until_adoption" : tactic =>
  `(tactic| repeat
    fail_if_success apply Composition.publish
    compose_start)

macro "prefix_leaves" : tactic =>
  `(tactic| repeat
    apply Release.leave
    case scan => cpp_ctor_eq
    case quiet => lifetime_eq)

-- The head depends on the actual post-store of the previous destructor.
-- The waiting and finished equations protect both sides of that cut.
elab "prefix_sweep " "[" blocks:num,* "]" "[" names:str,* "]" : tactic => do
  let addrs := blocks.getElems
  let dtors := names.getElems
  unless addrs.size == dtors.size do throwError "incomplete retirement ticket"
  for addr in addrs, dtor in dtors do
    evalTactic (← `(tactic| (
      apply Sweep.cons (x := ⟨⟨$addr,0⟩,0,$dtor⟩)
      case head => compose_leaf
      case waiting =>
        repeat
          apply Composition.later
          case head => lifetime_eq
        exact fun _ mem => by cases mem)))
  evalTactic (← `(tactic| (exact Sweep.nil; all_goals lifetime_eq)))

elab "prefix_plan " "[" adopted:str,* "]" "[" blocks:num,* "]" "[" names:str,* "]" :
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
      case calls => prefix_sweep [$blocks,*] [$names,*]
      case root => lifetime_eq
      prefix_leaves
      compose_caught)))
    unless (← getGoals).isEmpty do throwError "incomplete prefix reconstruction"
    setGoals siblings
  catch ex =>
    saved.restore
    throw ex

end PrefixPlan
