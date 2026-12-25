import Theseus.Syntax
import Lean.Elab.ConfigEval.Instances
import Lean.Meta.Reduce

/-! Syntax shared by the two loop proposal generators. No execution
rules or program proofs are needed to enumerate and inspect paths. -/
namespace Theseus.Framework.Buffer.LoopSyntax

inductive Val where
  | var (id : String)
  | lit (n : Int)
  | op (kind : String) (l r : Val)
  | read (version : Nat) (index : Val)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

abbrev Store := List (String × Val)
abbrev Tests := List (Val × Bool)

structure Context where
  ptr : String
  ints : List String

def shape (i : Info) (ty : Ty) (cat : Cat) : Except String Unit := do
  unless i.ty == ty && i.cat == cat do throw s!"unexpected type or category at {i.atLoc}"

def base (c : Context) (i : Info) (ptr : Expr) : Except String Unit := do
  shape i .int .lvalue
  let .cast k "LValueToRValue" (.var h id) := ptr | throw "expected a pointer read"
  shape k (.ptr .int) .prvalue
  shape h (.ptr .int) .lvalue
  unless id == c.ptr do throw s!"unknown pointer {id}"

/-- With no version, retain source names for the scalar analysis.
    With a version, freeze each lookup and array read at evaluation time. -/
def scalar (c : Context) (values : Store) (version : Option Nat) : Expr → Except String Val
  | .lit i n => do
    shape i .int .prvalue
    return .lit n
  | .cast i "LValueToRValue" (.var h id) => do
    shape i .int .prvalue
    shape h .int .lvalue
    if let some v := values.lookup id then return if version.isSome then v else .var id
    unless c.ints.contains id do throw s!"unknown integer {id}"
    return .var id
  | .cast i "LValueToRValue" (.binary j "[]" ptr index) => do
    shape i .int .prvalue
    base c j ptr
    let idx ← scalar c values version index
    return match version with
      | none => .op "[]" (.var c.ptr) idx
      | some n => .read n idx
  | .binary i op l r => do
    shape i .int .prvalue
    unless ["+", "-", "*", "/", "%"].contains op do throw s!"unsupported arithmetic {op}"
    return .op op (← scalar c values version l) (← scalar c values version r)
  | e => throw s!"unsupported integer expression at {e.info.atLoc}"

def test (c : Context) (values : Store) (version : Option Nat) (e : Expr) : Except String Val := do
  let .binary i op l r := e | throw "expected comparison"
  shape i .bool .prvalue
  unless ["<", ">", "<=", ">=", "==", "!="].contains op do
    throw s!"unsupported comparison {op}"
  return .op op (← scalar c values version l) (← scalar c values version r)

/- Both frontends use the same bounded path enumeration. Only the
    treatment of an update and the observations at a fork differ. -/
section
variable {α : Type}

private def appendPaths (a b : List α) : Except String (List α) := do
  unless a.length + b.length ≤ 256 do throw "more than 256 iteration paths"
  return a ++ b

/- Fuel limits syntax traversal, independently of the runtime iteration count. -/
variable (update : α → Expr → Except String α)
  (fork : α → Expr → Except String (Bool → α))

mutual
  def step (fuel : Nat) (stmt : Stmt) (p : α) : Except String (List α) := do
    let n+1 := fuel | throw "iteration syntax budget exceeded"
    match stmt with
    | .skip => return [p]
    | .eval e => return [← update p e]
    | .block ss | .seq ss => steps n ss [p]
    | .branch e yes no =>
      let choose ← fork p e
      appendPaths (← step n yes (choose true)) (← step n no (choose false))
    | _ => throw "expected updates or branches within the loop"

  private def steps (fuel : Nat) (ss : List Stmt) (paths : List α) :
      Except String (List α) := do
    let n+1 := fuel | throw "statement list budget exceeded"
    match ss with
    | [] => return paths
    | s :: rest =>
      let mut next := []
      for p in paths do
        next ← appendPaths next (← step n s p)
      steps n rest next
end

def sequence : Nat → List Stmt → Except String (List Stmt)
  | 0, _ => throw "function syntax budget exceeded"
  | _+1, [] => pure []
  | n+1, .skip :: tail => sequence n tail
  | n+1, .seq items :: tail => return (← sequence n items) ++ (← sequence n tail)
  | n+1, s :: tail => return s :: (← sequence n tail)

/-- Consume exactly one common comparison. Both arms must be present,
    and each retains its original source order. -/
def splitPaths (paths : List α) (tests : α → Tests) (set : α → Tests → α) :
    Except String (Val × List α × List α) := do
  let some ((test,_) :: _) := paths.head?.map tests | throw "no common guard"
  let mut yes := []
  let mut no := []
  for q in paths do
    let (v,b) :: tail := tests q | throw "unbalanced paths"
    unless v == test do throw "paths disagree on the branch operand"
    let rest := set q tail
    if b then yes := rest :: yes else no := rest :: no
  unless !yes.isEmpty && !no.isEmpty do throw "incomplete guard alternatives"
  return (test, yes.reverse, no.reverse)

end

def predicate (render : Val → Except String String) (v : Val) : Except String String := do
  let .op op l r := v | throw "expected a path comparison"
  let symbol ← match op with
    | "==" => pure "="
    | "!=" => pure "≠"
    | "<" => pure "<"
    | ">" => pure ">"
    | "<=" => pure "≤"
    | ">=" => pure "≥"
    | _ => throw s!"no checked comparison rule for {op}"
  return "(" ++ (← render l) ++ " " ++ symbol ++ " " ++ (← render r) ++ ")"

def indent (lines : List String) := lines.map ("  " ++ ·)

open Lean Meta Elab Command ConfigEval.EvalExpr

def fields (v : Lean.Expr) (name : Name) (arity : Nat) : MetaM (Array Lean.Expr) := do
  let v ← whnf v
  unless v.isAppOfArity name arity do throwError "expected {name} in loop proposal"
  return v.getAppArgs

/-- Reduce a checked selection, then decode the result under the same transparency. -/
def analyzePlanTerm {α : Type} (label kind : String) (term : Term)
    (decode : Lean.Expr → MetaM α) : CommandElabM α := liftTermElabM do
  let q ← Term.elabTermAndSynthesize term none
  withTransparency .all do
    let e ← whnf (← instantiateMVars q)
    if e.isAppOf ``Except.error then
      throwError "{label} analysis failed: {← evalStringExpr e.appArg!}"
    unless e.isAppOf ``Except.ok do throwError "expected a concrete {kind} definition"
    decode e.appArg!

def pair {α β : Type} (a : Lean.Expr → MetaM α) (b : Lean.Expr → MetaM β)
    (e : Lean.Expr) : MetaM (α × β) := do
  let vs ← fields e ``Prod.mk 4
  return (← a vs[2]!, ← b vs[3]!)

/-- The plan is computed by reduction. Bound recursion by its own tree
    height, since the unreduced expression can be just a name. -/
private def valueHeight : Val → Nat
  | .var _ | .lit _ => 1
  | .read _ idx => valueHeight idx + 1
  | .op _ l r => max (valueHeight l) (valueHeight r) + 1

private def readValAt : Nat → Lean.Expr → MetaM Val
  | 0, _ => throwError "inconsistent value depth in loop proposal"
  | n+1, e => do
    let v ← whnf e
    if v.isAppOfArity ``Val.var 1 then return .var (← evalStringExpr v.appArg!)
    if v.isAppOfArity ``Val.lit 1 then return .lit (← evalIntExpr v.appArg!)
    if v.isAppOfArity ``Val.read 2 then
      return .read (← evalNatExpr v.appFn!.appArg!) (← readValAt n v.appArg!)
    let xs ← fields v ``Val.op 3
    return .op (← evalStringExpr xs[0]!) (← readValAt n xs[1]!) (← readValAt n xs[2]!)

def readVal (e : Lean.Expr) : MetaM Val := do
  let h ← Lean.Meta.reduce (mkApp (mkConst ``valueHeight) e)
  readValAt (← evalNatExpr h) e

def readStore (e : Lean.Expr) := evalListExpr (pair evalStringExpr readVal) e
def readTests (e : Lean.Expr) := evalListExpr (pair readVal evalBoolExpr) e

def atSource (info : SourceInfo) (s : Syntax) : Syntax :=
  match s with
  | .node _ kind args =>
    .node info kind (args.attach.map fun child => atSource info child.val)
  | other => other.setInfo info
termination_by sizeOf s
decreasing_by
  apply Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem child.property)
  simp +arith

/-- Construct arguments by position. Only fixed tokens enter the generated command. -/
def layoutArgs (params : List String) (ptr len : String) : String :=
  String.intercalate ", " (params.map fun id =>
    if id == ptr then ".ptr a" else if id == len then ".int n" else ".int x")

def emitCommand (kind s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok cmd => elabCommand (atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "{kind} proof construction failed: {msg}\n{s}"

def requirePlan {α : Type} (stage : String) (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "{stage} stopped: {msg}"

end Theseus.Framework.Buffer.LoopSyntax
