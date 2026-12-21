import GroupedPrefix

/-! An opt-in destructor replay experiment. The existing constructor and
    assignment tactics still propose all existential data. Each packed
    equality is checked by lifetime_eq after those proposals. -/
namespace PackedLeaf
open Theseus Logic RollbackTrace Framework Framework.Failure Framework.LifetimeComposition
open scoped CoreLife.Validator

/-- All fields are terms of the original obligations. The full launch
state includes both barriers, the receiver, the continuation and the store. -/
structure Observation where
  storage : Storage
  phase : Phase
  generation : Nat
  destructor : Option String
  emptyKey : Bool
  launch : State
  actions : List (String × Value)
  members : List (String × Value)
  receiver : Option (Option Block)

/-- The launch projection uses the supplied continuation and stack.
The remaining projections are independent of those parameters. -/
theorem packed {p : Program} {a : Addr} {b : Block} {m mid : Memory} {g : Nat}
    (f : Definition p)
    (present : m.blocks[a.block]? = some (some b))
    (nz : a.block ≠ 0) (notMain : f.key != "main")
    (body : Exec p f.fn.body (destroying m a b) mid)
    (checks : ∀ (k : Code) (vs : Stack),
      Observation.mk b.storage b.phase b.generation b.destructor f.key.isEmpty
        (autoDestroy p f.key (.loc a) k vs m) mid.actions
        (mid.leave.memberActions (.loc a)) (mid.leave.blocks[a.block]?) =
      Observation.mk .member .live g (some f.key) false
        (.live (.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
          (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k))
          vs (destroying m a b)) [] [] (some (some {b with phase := .destroying}))) :
    Leaf p ⟨a,g,f.key⟩ m (mid.leave.finishDestruction (.loc a)) := by
  have fixed := checks [] []
  exact Leaf.explicit f present (congrArg Observation.storage fixed) nz
    (congrArg Observation.phase fixed) (congrArg Observation.generation fixed)
    (congrArg Observation.destructor fixed) (congrArg Observation.emptyKey fixed) notMain
    (fun k vs => congrArg Observation.launch (checks k vs)) body
    (congrArg Observation.actions fixed) (congrArg Observation.members fixed)
    (congrArg Observation.receiver fixed)

open Lean Meta Elab Tactic

/-- Only the tactic proving the same body judgment can vary. -/
def replayWithBody (bodyProof : TSyntax `tactic) : TacticM Unit := withMainContext do
  let_expr Leaf p t _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a destructor leaf"
  let key ← mkAppM ``Ticket.dtor #[t]
  let query ← mkAppM ``definition #[p,key]
  unless (← whnf query).isAppOf ``Except.ok do throwError "unknown destructor {key}"
  let f ← Term.exprToSyntax (← mkAppM ``Framework.checked #[query, ← mkEqRefl (mkConst ``Bool.true)])
  evalTactic (← `(tactic| (
    apply PackedLeaf.packed $f
    case present => cpp_ctor_eq
    case nz => exact of_decide_eq_true rfl
    case notMain => exact of_decide_eq_true rfl
    case body => $bodyProof:tactic
    case checks => intros; lifetime_eq)))

-- First comparison. The body is the original cpp_member_body.
elab "packed_leaf" : tactic => do
  PackedLeaf.replayWithBody (← `(tactic| cpp_member_body))

end PackedLeaf

/-! Keep each intermediate memory as a reducible expression with a checked
definition. Factor completed continuations from inside out. No definition
can reference an outstanding goal. -/
namespace SplitPrefix
open Theseus Framework Framework.Failure Framework.LifetimeComposition Composition
open scoped CoreLife.Validator
open Lean Meta Elab Tactic

private def namedMemory (target : Lean.Expr) : MetaM Lean.Expr := do
  let memory ← match_expr target with
    | Sweep _ _ m _ => pure m
    | Acquire _ state _ _ =>
      let_expr State.live _ _ m := state | throwError "missing construction memory"
      pure m
    | Release _ _ state _ _ =>
      let_expr State.live _ _ m := state | throwError "missing unwind memory"
      pure m
    | _ => throwError "unknown cut"
  if memory.hasMVar then throwError "outstanding memory premise"
  let small ← mkAuxDefinition (← mkAuxDeclName `prefixStore) (mkConst ``Memory) memory
    (compile := false)
  return target.replace fun t => if t == memory then some small else none

private structure Cut where
  parent : MVarId
  child : MVarId

private def beginCut : TacticM Cut := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let short ← namedMemory target
  let fresh ← mkFreshExprSyntheticOpaqueMVar short
  replaceMainGoal [fresh.mvarId!]
  return ⟨g,fresh.mvarId!⟩

private def closeCuts (cuts : Array Cut) : TacticM Unit := do
  for c in cuts.reverse do
    c.parent.withContext do
      let target ← instantiateMVars (← c.parent.getType)
      let ty ← instantiateMVars (← c.child.getType)
      let proof ← instantiateMVars (mkMVar c.child)
      if target.hasMVar || ty.hasMVar || proof.hasMVar || proof.hasSorry then
        throwError "unfinished prefix cut"
      unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) target ty do
        throwError "changed prefix cut"
      let lemma ← withOptions (Elab.async.set · false) <| mkAuxTheorem ty proof
      c.parent.assign lemma

elab "split_prefix_sweep " "[" blocks:num,* "]" "[" names:str,* "]" : tactic => do
  let addrs := blocks.getElems
  let dtors := names.getElems
  unless addrs.size == dtors.size do throwError "incomplete retirement ticket"
  let mut cuts := #[]
  for addr in addrs, dtor in dtors, i in [:addrs.size] do
    -- The empty case must typecheck against the actual suffix.
    let wait ← if i + 1 == addrs.size then
        `(tactic| exact fun _ mem => by cases mem)
      else
        `(tactic| (apply GroupedPrefix.preserve; lifetime_eq))
    evalTactic (← `(tactic| (
      apply Sweep.cons (x := ⟨⟨$addr,0⟩,0,$dtor⟩)
      case head => packed_leaf
      case waiting => $wait:tactic)))
    cuts := cuts.push (← beginCut)
  evalTactic (← `(tactic| (exact Sweep.nil; all_goals lifetime_eq)))
  closeCuts cuts

/-- Same three arrays and rollback discipline as prefix_plan. -/
elab "split_prefix_plan " "[" adopted:str,* "]" "[" blocks:num,* "]" "[" names:str,* "]" :
    tactic => withMainContext do
  let saved ← saveState
  try
    let siblings := (← getGoals).drop 1
    setGoals [← getMainGoal]
    let labels := adopted.getElems
    unless !labels.isEmpty && labels.size == blocks.getElems.size &&
        labels.size == names.getElems.size do throwError "incomplete prefix plan"
    evalTactic (← `(tactic| refine ⟨_,rfl,?_⟩))
    let mut cuts := #[]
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
      cuts := cuts.push (← beginCut)
    evalTactic (← `(tactic| (
      prefix_until_adoption
      prefix_leaves
      apply Release.abort
      case broken => cpp_pending
      case nz => exact of_decide_eq_true rfl
      case debt => rfl
      case calls => split_prefix_sweep [$blocks,*] [$names,*]
      case root => lifetime_eq
      prefix_leaves)))
    cuts := cuts.push (← beginCut)
    evalTactic (← `(tactic| compose_caught))
    unless (← getGoals).isEmpty do throwError "incomplete prefix reconstruction"
    closeCuts cuts
    setGoals siblings
  catch ex =>
    saved.restore
    throw ex

end SplitPrefix
