import Theseus.Framework.Resumption
import Theseus.Framework.ActivationMode
import Theseus.Framework.Client

/-!
A direct three-argument initializer. A location expression can occur in
any of three positions in the evaluation order. The other two arguments
postincrement a second scalar. The contract sees both possible parameter
tuples. No commutativity or preferred order is assumed.
-/
noncomputable section
namespace Theseus.Framework.Resumption
open Logic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {k : Code} {vs : Stack}
  {φ : Condition} {a b : Addr} {x y : Int} {u v : Block}

def Dispatch (p : Program) (name : String) (site : Info) (k : Code) (vs : Stack)
    (_refId _countId : String) (a b : Addr) (g h : Nat) (x y : Int) (out : Memory)
    (φ : Condition) : Prop :=
  ∀ γ order args j l,
    ((j = y ∧ l = y+1) ∨ (j = y+1 ∧ l = y)) →
    gather order args = ([.loc a,.num j,.num l],vs) →
    world γ out ∗ point γ a g x ∗ point γ b h (y+1+1) ⊢
      wp p (.live (.invoke site name order :: k) args out) [] (post φ)

def incremented (v : Block) (y : Int) := {v with cells := v.cells.insert 0 (.num (y+1))}

def twice (m : Memory) (b : Addr) (v : Block) (y : Int) :=
  putInt (putInt m b v (y+1)) b (incremented v y) (y+1+1)

theorem issueTwice (γ : GName) (ref : HasInt m a u x) (counter : HasInt m b v y)
    (apart : a.block ≠ b.block) :
    world γ {} ⊢ |==> (world γ (twice m b v y) ∗
      point γ a u.generation x ∗ point γ b v.generation (y+1+1)) := by
  have begin := start_two (γ := γ) ref counter apart
  have step := write_point (γ := γ) counter (y+1)
  have again := write_point (γ := γ) (counter.put (y+1)) (y+1+1)
  unfold twice incremented
  iintro W
  imod begin $$ W with ⟨W,A,B⟩
  imod step $$ [$W $B] with ⟨W,B⟩
  imod again $$ [$W $B] with ⟨W,B⟩
  imodintro
  iframe

def inc (i j : Info) (id : String) := Expr.unary i "++" true (.var j id)

theorem Begin.increments {site i j l r f : Info} {name refId countId : String}
    (refAt : m.lookup refId = .ok (.loc a)) (counterAt : m.lookup countId = .ok (.loc b))
    (ref : HasInt m a u x) (counter : HasInt m b v y) (apart : a.block ≠ b.block)
    (ty₁ : i.ty = .int) (ty₂ : l.ty = .int)
    (first : m.modifiable (.loc b) = .ok ())
    (second : (putInt m b v (y+1)).modifiable (.loc b) = .ok ())
    (fits₁ : Fits (y+1)) (fits₂ : Fits (y+1+1))
    (dispatch : Dispatch p name site k vs refId countId a b u.generation v.generation x y
      (twice m b v y) φ) :
    Begin p (.live (.eval (.call site name
      [.var f refId,inc i j countId,inc l r countId]) :: k) vs m) φ := by
  intro γ
  have one {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) m (.num y) (putInt m b v (y+1)) :=
    Eval.postinc (Eval.var counterAt) ty first counter.load fits₁ (counter.write _)
  have two {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) (putInt m b v (y+1)) (.num (y+1)) (twice m b v y) :=
    Eval.postinc (Eval.var counterAt) ty second (counter.put (y+1)).load fits₂
      ((counter.put (y+1)).write _)
  refine Arguments.call3 (C := fun s => iprop(world γ {} ⊢ wp p s [] (post φ)))
    (fun _ _ h rest => To.wp h rest) (fun orders => wp_call_orders orders)
    (Eval.var refAt) (Eval.var (m := putInt m b v (y+1)) refAt)
    (Eval.var (m := twice m b v y) refAt)
    (one ty₁) (one ty₂) (two ty₁) (two ty₂) ?_
  intro order args cases
  have permissions := issueTwice γ ref counter apart
  rcases cases with h | h
  · exact permissions.trans ((bupd_mono
      (dispatch γ order args _ _ (.inl ⟨rfl,rfl⟩) h)).trans wp_update)
  · exact permissions.trans ((bupd_mono
      (dispatch γ order args _ _ (.inr ⟨rfl,rfl⟩) h)).trans wp_update)

open Logic Lean Meta Elab Tactic

/-- A local or imported application adapter proving Dispatch. Its first
argument must be an opaque contract available in the local context. -/
register_label_attr cpp_initializer

local syntax "cpp_order_begin" : tactic
macro_rules
| `(tactic| cpp_order_begin) =>
  `(tactic| first
    | refine Begin.step Arguments.block ?_
    | refine Begin.step Arguments.seq ?_
    | refine Begin.step Arguments.attempt ?_
    | refine Begin.step (Arguments.declLit rfl rfl) ?_
    | refine Begin.step (Arguments.declCall rfl) ?_)

local syntax "cpp_order_increment" : tactic
macro_rules
| `(tactic| cpp_order_increment) =>
  `(tactic| (
    apply Begin.increments
    case refAt | counterAt => cpp_scope_eq
    case ref | counter => cpp_live_int
    case apart => exact of_decide_eq_true rfl
    case ty₁ | ty₂ | first | second => rfl
    case' fits₁ => try unfold Fits; decide +kernel
    case' fits₂ => try unfold Fits; decide +kernel))

local elab "cpp_order_dispatch" : tactic => withMainContext do
  let_expr Dispatch _ key i _ _ _ _ _ _ _ _ _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a contracted invocation"
  let loc ← whnf (← mkAppM ``Info.atLoc #[i])
  let base ← saveState
  let mut found := none
  for reg in ← labelled `cpp_initializer do
    let rule ← Term.exprToSyntax (← mkConstWithFreshMVarLevels reg)
    let ok ← try
      withoutRecover <| evalTactic (← `(tactic| (apply $rule; case api => assumption)))
      pure true
    catch _ => pure false
    if ok then
      if found.isSome then throwError "{loc}: ambiguous contracts for {key}"
      found := some (← saveState)
    base.restore
  let some hit := found | throwError "{loc}: missing contract for {key}"
  hit.restore

/-- Prefer ownership supplied by the caller and the returned borrow.
The memory access itself is always checked, including at fresh bindings. -/
macro "cpp_order_read" : tactic =>
  `(tactic| repeat' first
    | (first | apply Source.Reads.localInt | apply Activation.readNoOp
       case lookup => cpp_scope_eq
       case load =>
         first
         | (apply HasInt.load
            apply HasInt.transport
            case h => assumption
            all_goals rfl)
         | cpp_scope_eq)
    | cpp_read_step)

private def resumeStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
    | refine Complete.step (Arguments.initInt rfl) ?_
    | refine Complete.step (Arguments.catchInt rfl rfl rfl) ?_
    | refine Complete.step (Arguments.propagate rfl rfl) ?_
    | refine Complete.step Arguments.block ?_
    | refine Complete.step (Arguments.jumpScope rfl) ?_
    | refine Complete.step Arguments.bypass ?_
    | refine Complete.step (Arguments.leave rfl) ?_
    | refine Complete.step (Arguments.endCaught rfl) ?_
    | refine Complete.step (Arguments.mainReturn rfl) ?_
    | apply Complete.ret; case' read => cpp_order_read
    | (apply Complete.branch
       case' test =>
         first
           | apply Source.Test.lt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.gt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.le ⟨rfl,rfl,rfl⟩
           | apply Source.Test.ge ⟨rfl,rfl,rfl⟩
         all_goals cpp_order_read
       all_goals first
         | intro h; exact (h (by decide +kernel)).elim
         | intro h; exact (absurd h (by decide +kernel)).elim
         | intro h)
    | apply Complete.done))

/-- Carry each user-written return site through the silent exit sequence. -/
local elab "cpp_order_resume" : tactic => withMainContext do
  let_expr Complete _ s _ _ := ← instantiateMVars (← getMainTarget)
    | throwUnsupportedSyntax
  let parent ← (← getMainGoal).getTag
  let site ← do
    let_expr State.live k _ _ := ← whnf s | pure none
    let_expr List.cons _ op _ := ← whnf k | pure none
    let_expr Instr.exec stmt := ← whnf op | pure none
    if (← whnf stmt).isAppOf ``Stmt.ret then
      getStringValue? <$> whnf (← mkAppM ``statementSite #[stmt])
    else pure none
  let others := (← getGoals).drop 1
  resumeStep
  for g in ← getGoals do
    if others.contains g then continue
    let tag ← g.getTag
    if let some loc := site then
      g.setTag (tag ++ Name.mkSimple loc)
    else if !parent.isPrefixOf tag then
      g.setTag (parent ++ tag)

private def execute : TacticM Unit := withMainContext do
  let user ← getLCtx
  let siblings := (← getGoals).drop 1
  evalTactic (← `(tactic| focus
    refine beginMain rfl ?_
    repeat cpp_order_begin
    cpp_order_increment
    case' dispatch => cpp_order_dispatch
    all_goals try first | rfl | decide +kernel | (unfold Fits; decide +kernel)
    all_goals repeat intro
    repeat' cpp_order_resume
    repeat' first
      | assumption | rfl | exact Or.inl rfl | exact Or.inr rfl
      | decide +kernel | (unfold Fits; decide +kernel) | apply And.intro))
  setGoals (← (← getGoals).mapM fun g => g.withContext do
    if siblings.contains g then return g
    let aux := (← getLCtx).getFVarIds.filter (!user.contains ·)
    g.tryClearMany aux)

@[tactic cppClient] private def ordered : Tactic := fun _ => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.isAppOf ``Prove then
    execute
  else if goal.isAppOf ``VerifiedMain && !(← labelled `cpp_initializer).isEmpty then
    let base ← saveState
    try
      withoutRecover do
        evalTactic (← `(tactic| apply verified))
        execute
    catch _ =>
      base.restore
      throwUnsupportedSyntax
  else throwUnsupportedSyntax

end Theseus.Framework.Resumption
