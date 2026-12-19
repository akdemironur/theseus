import Theseus.Framework.Effect
import Theseus.Framework.Reference

/-! Source-directed scalar main proofs. At a call, use a unique local
    contract on the declared program, function and argument value.
    The direct call rules recheck the lookup, liveness, shape, frame
    disjointness, result initialization and every resumed generation. -/

namespace Theseus.Framework.Client
open Logic Lean Meta Elab Tactic

/-- C++ parses a minus before an integer literal as a separate unary
operation. Check both the operand conversion and the negation. -/
theorem negative {p : Program} {m mid out : Memory} {id : String} {i j : Info}
    {a : Addr} {n answer : Int} {ss : List Stmt}
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,a))
    (operand : literal j n = .num n) (ty : i.ty = .int) (fit : Fits (-n))
    (write : mid.initScalar a (.num (-n)) = .ok out)
    (rest : let _loc : Source.Local := ⟨a,-n⟩; Source.Main p out ss answer) :
    Source.Main p m (.seq [.decl ⟨id,.int,false⟩ (.unary i "-" false (.lit j n))] :: ss) answer := by
  have run : Exec p (.decl ⟨id,.int,false⟩ (.unary i "-" false (.lit j n))) m out := by
    intro k vs
    let tail := Instr.initLocal i ⟨id,.int,false⟩ a :: k
    refine To.step (u := .live (.eval (.unary i "-" false (.lit j n)) :: tail) vs mid) ?_ rfl ?_
    · change [startLocal ⟨id,.int,false⟩ (.unary i "-" false (.lit j n)) k vs m] = _
      simp [startLocal, arrayType, reserve, Expr.info, tail]
    refine To.step (u := .live (.eval (.lit j n) :: .unary i "-" false :: tail) vs mid) rfl rfl ?_
    refine (Eval.lit _ _).trans ?_
    rw [operand]
    refine To.step (u := .live tail (.num (-n) :: vs) mid) ?_ rfl (Arguments.initInt write)
    change [applyUnary i "-" false tail (.num n :: vs) mid] = _
    simp [applyUnary, pop, unaryOp, ty, Theseus.checked, Bind.bind, Except.bind,
      Pure.pure, Except.pure, arithmetic_int fit]
  exact fun γ => To.wp (To.compose Arguments.seq (run _ _)) (rest γ)

private structure Site where
  key : String
  arg : String
  loc : String

private def next? : List Stmt → Option Site
  | .seq [.decl _ (.call i key [.var _ x])] :: _ => some ⟨key, x, i.atLoc⟩
  | _ => none

/-- A hint for instantiation only. The proof of the call still has to
    establish all physical premises in the store after reservation. -/
private def argument? (m : Memory) (x : String) : Option (Addr × Int) := do
  let .ok (.loc a) := m.lookup x | none
  let .ok (.num n) := m.load (.loc a) | none
  some (a, n)

private structure Use where
  proof : Lean.Expr
  goals : List MVarId
  effect : Bool

/-- Instantiate a contract against the actual call. In the raw Call form,
    abstract its ghost and machine arguments back out. The resulting proof
    must have the full RefEffect type, including the exact frame, new store
    and generation. No guessed context or precondition is accepted. -/
private def specialize (decl p key input : Lean.Expr) : MetaM (Option Use) := do
  let type ← inferType decl
  unless ← isProp type do return none
  let some contract ← if type.isForall || type.isAppOf ``RefSpec || type.isAppOf ``RefEffect
    then pure (some type) else unfoldDefinition? type | return none
  let (args, _, result) ← forallMetaTelescope contract
  let (q, fn, n, z, ctx, effect) ← match_expr result with
    | RefSpec q name n z _ => pure (q, ← mkAppM ``refName #[name], n, z, #[], false)
    | RefEffect q fn n z => pure (q, fn, n, z, #[], true)
    | Call γ q i fn _ _ m pre k vs post =>
      let_expr point _ a g n := pre | return none
      let_expr intPost _ _ _ z _ := post | return none
      pure (q, fn, n, z, #[γ,i,k,vs,m,a,g], true)
    | _ => return none
  unless ctx.all args.contains && ctx.toList.eraseDups.length == ctx.size do return none
  unless ← isDefEq q p do return none
  unless ← isDefEq fn key do return none
  unless ← isDefEq n input do return none
  let mut goals := []
  for a in args do
    if ctx.contains a then continue
    unless ← a.mvarId!.isAssigned do
      let premise ← instantiateMVars (← inferType a)
      unless ← isProp premise do return none
      if !ctx.isEmpty && premise.hasExprMVar then
        let closed ← mkForallFVars ctx premise (binderInfoForMVars := .default)
        if closed.hasExprMVar then return none
        let h ← mkFreshExprMVar closed
        a.mvarId!.assign (mkAppN h ctx)
        goals := goals ++ [h.mvarId!]
      else
        goals := goals ++ [a.mvarId!]
  let proof ← mkLambdaFVars ctx (← instantiateMVars (mkAppN decl args))
    (binderInfoForMVars := .default)
  if !ctx.isEmpty then
    let z ← instantiateMVars z
    if z.hasExprMVar then return none
    let want ← mkAppM ``RefEffect #[p,key,input,z]
    unless ← isDefEq (← inferType proof) want do return none
  return some ⟨proof, goals, effect⟩

elab "cpp_client_call" : tactic => withMainContext do
  let (p,m,ss,resume) ← match_expr ← instantiateMVars (← getMainTarget) with
    | Source.Main p m ss _ => pure (p,m,ss,false)
    | Source.Resume p m _ _ _ _ ss _ => pure (p,m,ss,true)
    | _ => throwError "expected a main program call"
  let_expr Option.some _ site := ← whnf (← mkAppM ``next? #[ss])
    | throwError "expected a direct int reference call"
  let key ← whnf (← mkAppM ``Site.key #[site])
  let loc ← whnf (← mkAppM ``Site.loc #[site])
  let arg ← whnf (← mkAppM ``Site.arg #[site])
  let_expr Option.some _ pair := ← whnf (← mkAppM ``argument? #[m,arg])
    | throwError "{loc}: no live reference argument {arg}"
  let addr ← whnf (← mkAppM ``Prod.fst #[pair])
  let input ← reduce (← mkAppM ``Prod.snd #[pair])
  let mut choices := #[]
  let mut frame := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if !resume && d.isLet && d.type.isConstOf ``Source.Local then
      unless ← isDefEq (← mkAppM ``Source.Local.addr #[d.toExpr]) addr do
        frame := some d.toExpr
    if let some u ← specialize d.toExpr p key input then choices := choices.push u
  if choices.isEmpty then
    throwError "{loc}: missing contract for {key} at value {input}"
  let #[chosen] := choices
    | throwError "{loc}: ambiguous contracts for {key} at value {input} ({choices.size} matches)"
  let spec ← Term.exprToSyntax chosen.proof
  match frame with
  | some f =>
    let localVar ← Term.exprToSyntax f
    if chosen.effect then evalTactic (← `(tactic| cpp_effect $spec framing $localVar))
    else evalTactic (← `(tactic| cpp_use $spec framing $localVar))
  | none =>
    if chosen.effect then evalTactic (← `(tactic| cpp_effect $spec))
    else evalTactic (← `(tactic| cpp_use $spec))
  for g in chosen.goals do
    g.setTag (Name.mkSimple ((getStringValue? loc).getD "precondition"))
  setGoals ((← getGoals) ++ chosen.goals)

private def remaining : TacticM Lean.Expr := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let ss ← match_expr t with
    | Source.Main _ _ ss _ => pure ss
    | Source.Resume _ _ _ _ _ _ ss _ => pure ss
    | _ => throwError "expected a main or resumed caller"
  return ss

private def continuing : TacticM Bool := withMainContext do
  return (← whnf (← mkAppM ``next? #[← remaining])).isAppOf ``Option.some

private def returnSite : TacticM String := withMainContext do
  let_expr List.cons _ s _ := ← whnf (← remaining) | return ""
  let loc ← whnf (← mkAppM ``statementSite #[s])
  return (getStringValue? loc).getD ""

/-- Keep residual arithmetic readable without changing the hypotheses
    supplied by the caller. Drop auxiliary locals only when unused. -/
private def expose (before : LocalContext) (g : MVarId) : MetaM MVarId := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let h ← match_expr target with
    | Eq ty lhs rhs =>
      if ty.isConstOf ``Int && !lhs.hasExprMVar && !rhs.hasExprMVar then
        g.change (← mkEq (← reduce lhs) (← reduce rhs))
      else pure g
    | _ => pure g
  h.tryClearMany ((← getLCtx).getFVarIds.filter (!before.contains ·))

elab "cpp_client_run" : tactic => focus do
  let before ← withMainContext getLCtx
  evalTactic (← `(tactic| repeat first
    | cpp_local x
    | (refine negative rfl rfl rfl (by unfold Fits; decide) rfl ?_; intro x)))
  while ← continuing do
    evalTactic (← `(tactic| cpp_client_call))
  let pending := (← getGoals).drop 1
  let loc ← returnSite
  evalTactic (← `(tactic| focus
    first | cpp_recover kept | apply Source.Main.finish
    repeat refine Source.Finish.declare rfl rfl ?_
    apply Source.Finish.ret
    focus repeat' first | exact Source.Reads.kept kept rfl | cpp_read_step))
  for g in ← getGoals do
    if !pending.contains g && !loc.isEmpty then
      g.setTag (Name.mkSimple loc)
  evalTactic (← `(tactic| all_goals try first
    | assumption | decide +kernel | (unfold Fits; decide +kernel) | rfl | cpp_range))
  setGoals (← (← getGoals).mapM fun g => expose before g)

end Theseus.Framework.Client

namespace Theseus.Framework
open Lean Elab Tactic

/-- A downstream module can handle another client judgment by registering
    an elaborator. Use throwUnsupportedSyntax for an inapplicable rule. -/
syntax (name := cppClient) "cpp_client" : tactic

@[tactic cppClient] def scalarClient : Tactic := fun _ => withMainContext do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Logic.VerifiedMain do
    throwUnsupportedSyntax
  evalTactic (← `(tactic| focus (cpp_main; cpp_client_run)))

end Theseus.Framework
