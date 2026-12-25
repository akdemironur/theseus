import Theseus.Framework.Client
import Theseus.Framework.Projection
import Theseus.Framework.ResultGuard

/-! Callers with one indexed contract or two related contracts. Discovery
only supplies candidates. A proof must use the selected contracts at the
same program and satisfy the original entry and result obligations. -/
namespace Theseus.Framework
open Logic Lean Meta Elab Tactic

private def registered (reader : Name) :
    TacticM (Lean.Expr × Array (Lean.Expr × Lean.Expr)) := do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || !(← isProp decl.type) then continue
    let args := decl.type.getAppArgs
    if args.size < 2 then continue
    unless ← withoutModifyingMCtx (isDefEq args[args.size - 2]! p) do continue
    let family := mkAppN decl.type.getAppFn (args.extract 0 (args.size - 2))
    let some q ← observing? (mkAppM reader #[family,p]) | continue
    found := found.push (decl.toExpr,q)
  if found.isEmpty then throwUnsupportedSyntax
  return (p,found)

private def queryError (e : Lean.Expr) : MetaM String := do
  return String.intercalate " " (← ConfigEval.EvalExpr.evalListExpr ConfigEval.EvalExpr.evalStringExpr e)

private def atCall (loc : String) (step : TSyntax `tactic) : TacticM Unit := do
  let siblings := (← getGoals).drop 1
  evalTactic (← `(tactic| focus ($step:tactic; all_goals try rfl)))
  for g in ← getGoals do
    unless siblings.contains g do g.setTag ((← g.getTag).eraseMacroScopes ++ Name.mkSimple loc)

end Theseus.Framework

/-! A client using a literal array and a record, optionally probing a
callee before a final call. Source extraction supplies untrusted inputs.
A registered law still has to prove the actual entry, precondition and
requested answer for the exact same program and dictionary. -/
namespace Theseus.Framework.Aggregate
open Logic Part

structure Literal where
  info : Info
  value : Int

structure Local where
  param : Param
  start : String
  items : List Literal

structure Use where
  (key site first second : String)

structure Source where
  (array record : Local)
  probe : Option (ResultGuard × Use)
  conversion : String
  last : Use

def readLiteral (e : Expr) : Query Literal := do
  let .lit i n := e | throw [e.info.atLoc,"expected an integral literal"]
  return ⟨i,n⟩

private def readUse (e : Expr) : Query Use :=
  match e with
  | .specialization i name [a,b] | .call i name [a,b] =>
      .ok ⟨name,i.atLoc,a.info.atLoc,b.info.atLoc⟩
  | _ => .error [e.info.atLoc,"expected a two-argument call"]

private def readProbe (s : Stmt) : Query (ResultGuard × Use) := do
  let .branch (.cast i "IntegralToBoolean" call) (.block [.ret (some v)]) .skip := s
    | throw [statementSite s,"expected a guarded return"]
  let lit ← readLiteral v
  return (⟨i.atLoc,lit.info.atLoc,lit.value⟩,← readUse call)

def parse (p : Program) : Query Source := do
  let ss ← block (← definition p "main").fn.body
  let .seq [.arrayDecl arr (.initList ai xs)] :: recDecl :: tail := ss
    | throw ["expected a local array followed by a record"]
  let (r,.aggregate ri .braces ys) ← binding recDecl
    | throw [statementSite recDecl,"expected a braced record"]
  let (first,last) ← match tail with
    | [finish] => pure (none,finish)
    | [test,finish] => do pure (some (← readProbe test),finish)
    | _ => throw ["expected a final return with at most one preceding test"]
  let .ret (some (.cast result "NoOp" (.cast _ "IntegralCast" callee))) := last
    | throw [statementSite last,"expected a converted call result"]
  return ⟨⟨arr,ai.atLoc,← xs.mapM readLiteral⟩,⟨r,ri.atLoc,← ys.mapM readLiteral⟩,
    first,result.atLoc,← readUse callee⟩

/-- A dictionary interpretation is a proof obligation. The parser has no
access to the requested answer or to the implementation. -/
class Interface {ι : Type} (C : Program → ι → Prop) where
  Arguments : Type
  interpret : Source → Query Arguments
  index : Arguments → ι
  accepts : Arguments → Bool
  answer : Arguments → Int
  Entry : Program → Arguments → Prop
  verify : ∀ {p a}, Entry p a → accepts a = true → C p (index a) →
    VerifiedMain p (· = answer a) (fun _ => False)

variable {ι : Type} {p : Program} {i : ι} {C : Program → ι → Prop} [api : Interface C]

def arguments (S : Program → ι → Prop) [law : Interface S] (program : Program) :
    Query law.Arguments := parse program >>= law.interpret

private def applicable (_ : C p i) (a : api.Arguments) := api.index a = i

theorem close {z : Int} (contract : C p i) (a : api.Arguments)
    (key : api.index a = i) (entry : api.Entry p a) (pre : api.accepts a = true)
    (answer : api.answer a = z) : VerifiedMain p (· = z) (fun _ => False) := by
  subst z i
  exact api.verify entry pre contract

open Logic Lean Meta Elab Tactic

/-- Only registered local contracts for the current program participate.
The selected dictionary still has to check against the exact callee key. -/
@[tactic cppClient] private def execute : Tactic := fun _ => withMainContext do
  let (p,contracts) ← registered ``arguments
  let parsed ← whnf (← mkAppM ``parse #[p])
  let_expr Except.ok _ _ site := parsed
    | throwError "expected local literal array and record, optional probe and converted two-argument return"
  let final ← mkAppM ``Source.last #[site]
  let key ← whnf (← mkAppM ``Use.key #[final])
  let position ← whnf (← mkAppM ``Use.site #[final])
  let loc := (getStringValue? position).getD "call"
  let mut candidates := #[]
  let mut errors := #[]
  for (proof,q) in contracts do
    let packed ← whnf q
    if packed.isAppOf ``Except.error then
      errors := errors.push (← queryError packed.appArg!)
      continue
    let_expr Except.ok _ _ a := packed | continue
    let_expr Eq _ expected actual := ← whnf (← mkAppM ``applicable #[proof,a]) | continue
    if ← isDefEq expected actual then candidates := candidates.push (proof,q)
  if candidates.size != 1 then
    let name := (getStringValue? key).getD "call"
    let reason := if candidates.isEmpty then "no compatible dictionary" else "ambiguous dictionaries"
    let tag := String.intercalate " " ([loc,reason,"for",name] ++ errors.toList)
    (← getMainGoal).setTag (Name.mkSimple tag)
    return
  let proof ← Term.exprToSyntax candidates[0]!.1
  let query ← Term.exprToSyntax candidates[0]!.2
  atCall loc (← `(tactic| (
    refine close $proof (cpp_select% ($query)) rfl ?entry ?pre ?answer
    case' entry => try constructor <;> rfl)))

end Theseus.Framework.Aggregate

/-! A program may rely on two contracts sharing an abstract representation.
An installation supplies the required second contract, parameter extraction
and a derivation of the caller from both laws. -/
namespace Theseus.Framework.Companion
open Logic

class Interface {ι : Type} (C : Program → ι → Prop) where
  Extra : Type
  companion : Program → ι → Extra → Prop
  Arguments : Type
  inspect : Program → Part.Query Arguments
  site : Arguments → String
  answer : Arguments → Int
  accepts : Arguments → Bool
  Entry : Program → Arguments → Prop
  prove : ∀ {p i j q}, Entry p q → accepts q = true → C p i → companion p i j →
    VerifiedMain p (· = answer q) (fun _ => False)

variable {ι : Type} {p : Program} {i : ι} {C : Program → ι → Prop} [api : Interface C]

def read (S : Program → ι → Prop) [law : Interface S] (program : Program) :
    Part.Query law.Arguments := law.inspect program

private def requires (_ : C p i) (j : api.Extra) := api.companion p i j

private def position (_ : C p i) (q : api.Arguments) := api.site q

theorem verify {z : Int} (contract : C p i) (j : api.Extra) (second : api.companion p i j)
    (q : api.Arguments) (entry : api.Entry p q)
    (precondition : api.accepts q = true) (answer : api.answer q = z) :
    VerifiedMain p (· = z) (fun _ => False) := by
  subst z
  exact api.prove entry precondition contract second

/-! Only registered primary contracts for this program and companion
contracts at the same abstract index are eligible. The last parameter
of a candidate companion supplies its extra dictionary argument. -/

open Logic Lean Meta Elab Tactic

private def partners (first : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let mut out := #[]
  for other in ← getLCtx do
    if other.isImplementationDetail || !other.type.isApp || !(← isProp other.type) then continue
    let key := other.type.appArg!
    let some expected ← observing? (mkAppM ``requires #[first,key]) | continue
    if ← withoutModifyingMCtx (isDefEq expected other.type) then
      out := out.push (key,other.toExpr)
  return out

@[tactic cppClient] private def execute : Tactic := fun _ => withMainContext do
  let (_,contracts) ← registered ``read
  let mut choices := #[]
  let mut site := none
  let mut failure := none
  for (proof,query) in contracts do
    let paired ← partners proof
    let packed ← whnf query
    if packed.isAppOf ``Except.error && !paired.isEmpty then
      failure := some (← queryError packed.appArg!)
      continue
    let_expr Except.ok _ _ a := packed | continue
    let pos ← whnf (← mkAppM ``position #[proof,a])
    site := some ((getStringValue? pos).getD "entry")
    for (key,second) in paired do
      choices := choices.push (proof,key,second,query)
  let some location := site | do
    if let some msg := failure then throwError "could not read paired caller, {msg}"
    throwUnsupportedSyntax
  let #[(contract,key,second,query)] := choices | do
    let cause := if choices.isEmpty then "missing compatible companion" else "ambiguous contracts"
    (← getMainGoal).setTag (Name.mkSimple (location ++ " " ++ cause))
    return
  let left ← Term.exprToSyntax contract
  let extra ← Term.exprToSyntax key
  let right ← Term.exprToSyntax second
  let parameters ← Term.exprToSyntax query
  atCall location (← `(tactic|
    refine verify $left $extra $right (cpp_select% ($parameters)) ?entry ?precondition ?answer))

end Theseus.Framework.Companion
