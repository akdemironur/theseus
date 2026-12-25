import Theseus.Framework.Select
import Theseus.Logic.LoopSyntax
import Theseus.Framework.Client

/-! A callback updates an integer through a reference and returns the
updated value. The count local is consumed by the loop and the parameter
storage is retired at return. Call sites recover the callee and both
arguments from the import. Matches checks the complete function. -/
namespace Theseus.Framework.Counted
open Logic

/-- A mathematical annotation gives the cell value for each remaining
count. The public effect retains exactly its original strength. -/
def Annotated (p : Program) (key : String) (x k z : Int) (_inv : Nat → Int) : Prop :=
  CountEffect p key x k z

def fromBody (p : Program) (key : String) : Except (List String) ManyProof.Source := do
  let d ← definition p key
  let [x,c] := d.fn.params | throw ["expected two parameters in", key]
  let .block [.loop (.binary test _ _ zero)
      (.block [.eval (.call call op [arg]),.eval (.unary dec _ _ count)]) _ _,
      .ret (some ret)] := d.fn.body | throw ["expected a counted callback in",key]
  if direct : isVirtual key = false then
    if plain : x.id ≠ "this" then
      if distinct : x.id ≠ c.id then
        let loc := ManyProof.Locations.mk test.atLoc zero.info.atLoc call.atLoc arg.info.atLoc
          dec.atLoc count.info.atLoc ret.info.atLoc
        return ⟨key,op,x.id,c.id,loc,direct,plain,distinct⟩
  throw ["invalid counted reference parameters in",key]

def fromMain (p : Program) : Except (List String) IntClients.MainSource := do
  let d ← definition p "main"
  let .block [.seq [.decl x (.lit a n)],.seq [.decl c (.lit b k)],
      .seq [.decl y (.call call op [arg,copy])],.ret (some (.binary ret _ _ right))] := d.fn.body
    | throw ["expected two initializers, a reference/count call and a return"]
  if xc : x.id ≠ c.id then
    if xy : x.id ≠ y.id then
      if cy : c.id ≠ y.id then
        let loc := IntClients.MainLocations.mk a.atLoc b.atLoc call.atLoc arg.info.atLoc
          copy.info.atLoc ret.atLoc right.info.atLoc
        return ⟨loc,op,x.id,c.id,y.id,n,k,xc,xy,cy⟩
  throw ["expected distinct local IDs in main"]

variable {p : Program} {key : String} {x k z : Int} {I : Nat → Int}

theorem prove (d : ManyProof.Source) (selected : d.fn = key)
    (full : d.Matches p) (fits : Fits x) (positive : 0 ≤ k) (bounded : k ≤ 2147483647)
    (init : I k.toNat = x) (exit : I 0 = z)
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ k → CanonicalRefEffect p d.callee (I (r+1)) (I r)) :
    Annotated p key x k z I := by
  subst key
  exact counted_loop_canonical full fits positive bounded I init exit step

theorem advance {y : Int} (op : CanonicalRefEffect p key x y) (same : y = z) :
    CanonicalRefEffect p key x z := same ▸ op

theorem call {Q : Int → Prop} (d : IntClients.MainSource) (full : d.Matches p)
    (op : CountEffect p d.fn d.n d.k z) (nfit : Fits d.n) (kfit : Fits d.k)
    (fits : Fits (z+d.k)) (ret : Q (z+d.k)) :
    VerifiedMain p Q (fun _ => False) :=
  counted_main full nfit kfit op fits ret

/-- A call with no unique contract remains a real proof obligation.
The user can still supply a result witness and a contract explicitly. -/
theorem pending {Q : Int → Prop} (d : IntClients.MainSource) (full : d.Matches p)
    (fn : String) (n k : Int) (key : d.fn = fn) (first : d.n = n) (second : d.k = k)
    (nfit : Fits n) (kfit : Fits k)
    (needs : ∃ z, CountEffect p fn n k z ∧ Fits (z+k) ∧ Q (z+k)) :
    VerifiedMain p Q (fun _ => False) := by
  subst fn n k
  obtain ⟨_,op,fit,ret⟩ := needs
  exact call d full op nfit kfit fit ret

open Lean Meta Elab Tactic Logic

private structure Use where
  term : Lean.Expr
  obligations : List MVarId

/-- Match the ABI, program and all input values. Unknown computational
arguments are not invented. Every unresolved proposition remains a goal. -/
private def specialize (decl p key x : Lean.Expr) (count : Option Lean.Expr) :
    MetaM (Option Use) := do
  let ty ← inferType decl
  unless ← isProp ty do return none
  let some spec ← if ty.isForall || ty.isAppOf ``RefSpec || ty.isAppOf ``CanonicalRefEffect ||
      ty.isAppOf ``CountEffect then pure (some ty) else unfoldDefinition? ty | return none
  let (args, _, result) ← forallMetaTelescope spec
  let (program,fn,input,n,out) ← match_expr result with
    | RefSpec q op a b z =>
      unless ← isDefEq b z do return none
      pure (q, ← mkAppM ``refName #[op],a,none,b)
    | CanonicalRefEffect q op a b => pure (q,op,a,none,b)
    | CountEffect q op a k b => pure (q,op,a,some k,b)
    | _ => return none
  unless ← isDefEq p program <&&> isDefEq key fn <&&> isDefEq x input do return none
  match count, n with
  | some expected, some given => unless ← isDefEq expected given do return none
  | none, none => pure ()
  | _, _ => return none
  if (← instantiateMVars out).hasExprMVar then return none
  let mut goals := []
  for arg in args do
    if ← arg.mvarId!.isAssigned then continue
    let premise ← instantiateMVars (← inferType arg)
    if premise.hasExprMVar || !(← isProp premise) then return none
    goals := arg.mvarId! :: goals
  return some ⟨← instantiateMVars (mkAppN decl args),goals.reverse⟩

private def matching (p key x : Lean.Expr) (n : Option Lean.Expr) :
    TacticM (Array Use) := do
  let mut choices := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if let some hit ← specialize d.toExpr p key x n then
        choices := choices.push hit
  return choices

private def tag (choice : Use) (site : String) : TacticM Unit := do
  for g in choice.obligations do g.setTag (Name.mkSimple site)

private def label (projection : Name) (d : Lean.Expr) : MetaM String := do
  return (getStringValue? (← whnf (← mkAppM projection #[d]))).getD "counted"

private def checkedTerm (query : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``Framework.checked #[query, ← mkEqRefl (mkConst ``Bool.true)]

private def applyCallback : TacticM Unit := focus do
  evalTactic (← `(tactic| intro remaining within))
  withMainContext do
    let_expr CanonicalRefEffect p key x _ := ← instantiateMVars (← getMainTarget)
      | throwError "expected a canonical callback obligation"
    let_expr ManyProof.Source.callee desc := key | throwError "missing callback descriptor"
    let loc ← label ``ManyProof.Locations.call (← mkAppM ``ManyProof.Source.loc #[desc])
    let choices ← matching p (← whnf key) x none
    let #[choice] := choices
      | throwError "{loc}: expected one matching contract for {← whnf key}, found {choices.size}"
    tag choice loc
    let proof ← Term.exprToSyntax choice.term
    evalTactic (← `(tactic| refine advance $proof ?_))
    for g in ← getGoals do g.setTag (Name.mkSimple loc)
    setGoals ((← getGoals) ++ choice.obligations)

@[tactic cppEnter] private def enterCounted : Tactic := fun _ => withMainContext do
  let_expr Annotated p key _ _ _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let query ← mkAppM ``fromBody #[p,key]
  unless (← whnf query).isAppOf ``Except.ok do
    throwError "expected an imported counted callback in {key}"
  let selected ← checkedTerm query
  let loc ← mkAppM ``ManyProof.Source.loc #[selected]
  let test ← label ``ManyProof.Locations.test loc
  let exit ← label ``ManyProof.Locations.ret loc
  let d ← Term.exprToSyntax selected
  focus do
    evalTactic (← `(tactic| refine prove $d rfl rfl ?_ ?_ ?_ ?_ ?_ ?_))
    let goals ← getUnsolvedGoals
    let some step := goals.getLast? | throwError "missing callback obligation"
    for g in goals.dropLast, name in ["input","nonnegative","bound","initiation","exit"] do
      let site := if name == "exit" then exit else test
      g.setTag ((Name.mkSimple name) ++ Name.mkSimple site)
    setGoals [step]
    applyCallback
    setGoals (goals.dropLast ++ (← getGoals))

@[tactic cppClient] private def clientCounted : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let query ← mkAppM ``fromMain #[p]
  unless (← whnf query).isAppOf ``Except.ok do throwUnsupportedSyntax
  let d ← checkedTerm query
  let key ← whnf (← mkAppM ``IntClients.MainSource.fn #[d])
  let n ← reduce (← mkAppM ``IntClients.MainSource.n #[d])
  let k ← reduce (← mkAppM ``IntClients.MainSource.k #[d])
  let loc ← label ``IntClients.MainLocations.call (← mkAppM ``IntClients.MainSource.loc #[d])
  let choices ← matching p key n (some k)
  let desc ← Term.exprToSyntax d
  let #[choice] := choices
    | focus do
        let fn ← Term.exprToSyntax key
        let first ← Term.exprToSyntax n
        let second ← Term.exprToSyntax k
        evalTactic (← `(tactic|
          refine Counted.pending $desc ⟨rfl,rfl⟩ $fn $first $second rfl rfl rfl ?_ ?_ ?_))
        let reason := s!"expected one matching contract for {key}, found {choices.size}"
        for g in ← getGoals do g.setTag ((Name.mkSimple reason) ++ Name.mkSimple loc)
        evalTactic (← `(tactic| all_goals try (unfold Fits; decide +kernel)))
  tag choice loc
  let proof ← Term.exprToSyntax choice.term
  focus do
    evalTactic (← `(tactic| refine Counted.call $desc ⟨rfl,rfl⟩ $proof ?_ ?_ ?_ ?_))
    for g in ← getGoals do g.setTag (Name.mkSimple loc)
    setGoals ((← getGoals) ++ choice.obligations)
    evalTactic (← `(tactic| all_goals try first
      | assumption | rfl | decide +kernel
      | (unfold Fits; decide +kernel) | cpp_range))

end Theseus.Framework.Counted
