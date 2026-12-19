import Theseus.Framework.Conditions
import Theseus.Framework.ActivationMode

/-! Residual proof obligations. Metadata is local to the Lean goal so
backtracking, nested tactics and replay do not share a mutable registry.
Paths name rule applications and premises, independently of source offsets. -/
namespace Theseus.Framework.VC
open Lean Meta Elab Tactic

structure Context where
  route : String := ""
  kind : String := "proof"
  rule : String := ""
  first : String := ""
  last : String := ""
  resources : String := ""
  deriving Inhabited

def Context.tag (c : Context) (premise : String) : Name :=
  [c.route,c.kind,c.rule,c.first,c.last,c.resources,premise].foldl
    (fun n s => n ++ Name.mkSimple s) `vc

private def parts (tag : Name) :=
  tag.eraseMacroScopes.components.map (·.toStringWithSep "." false)

private def point (text : String) : Option (String × Nat × Nat) := do
  let col :: row :: files := (text.splitOn ":").reverse | none
  if files.isEmpty then none
  return (String.intercalate ":" files.reverse, ← row.toNat?, ← col.toNat?)

def context (tag : Name) : Context :=
  match parts tag with
  | "vc" :: route :: kind :: rule :: first :: last :: resources :: _ :: suffix =>
    {route := String.intercalate "." (route :: suffix), kind,rule,first,last,resources}
  | names =>
    let site := (names.reverse.find? fun s => (point s).isSome).getD ""
    let path := names.filter fun name => (point name).isNone
    {route := String.intercalate "." path, first := site, last := site}

/-- Field positions from imported syntax only. No source text heuristics.
The span ends at the last known source point rather than a presumed token size. -/
private def anchors : Nat → Lean.Expr → MetaM (Array String)
  | 0, _ => pure #[]
  | depth+1,e => do
    let e ← whnf e
    let some name := e.getAppFn.constName? | return #[]
    if name == ``Info.mk then
      let some s := getStringValue? (← whnf e.appArg!) | return #[]
      return #[s]
    unless [``Theseus.Expr,``Stmt,``List,``Option].contains name.getPrefix do return #[]
    let mut out := #[]
    for a in e.getAppArgs do
      out := out ++ (← anchors depth a)
    return out

def span (e : Lean.Expr) (c : Context) : MetaM Context := do
  let sites ← anchors 64 e
  let some start := sites.find? fun s => (point s).isSome | return c
  let some (file,row,col) := point start | return c
  let mut lo := (row,col)
  let mut hi := lo
  for site in sites do
    let some (path,r,k) := point site | continue
    if path == file then
      if r < lo.1 || (r == lo.1 && k < lo.2) then lo := (r,k)
      if r > hi.1 || (r == hi.1 && k > hi.2) then hi := (r,k)
  return {c with first := s!"{file}:{lo.1}:{lo.2}", last := s!"{file}:{hi.1}:{hi.2}"}

private def short (x : Lean.Expr) : MetaM String := do
  if x.hasExprMVar then return "?"
  let text := (← ppExpr x).pretty 160
  return if text.length ≤ 96 then text else (text.take 96).toString ++ "…"

private def headSite (ss : Lean.Expr) (c : Context) : MetaM Context := do
  let_expr List.cons _ stmt _ := ← whnf ss | return c
  span stmt c

def source (c : Context) (goal : Lean.Expr) : MetaM Context := withTransparency .all do
  if let .mdata metadata _ := goal then
    let rule := metadata.getString `theseus.operation
    unless rule.isEmpty do
      let site := metadata.getString `theseus.callSite
      let c := if (point site).isSome then {c with first := site, last := site} else c
      return {c with kind := "precondition", rule, resources := metadata.getString `theseus.receiver}
  match_expr goal with
  | Buffer.Runs _ input _ n xs ss _ =>
      headSite ss {c with resources := s!"slice {← short input} {← short xs}, slots {← short n}"}
  | Buffer.Read _ input _ xs e _ =>
      span e {c with resources := s!"slice {← short input} {← short xs}"}
  | Activation.Body _ _ _ ss _ own held _ =>
      headSite ss {c with resources := s!"{← short own}, private {← short held}"}
  | Activation.Cleaning _ _ _ _ queue _ own _ _ =>
      return {c with resources := s!"{← short own}, pending {← short queue}"}
  | Logic.Indexed.Rule _ _ _ _ own _ _ _ =>
      return {c with resources := ← short own}
  | Iris.BI.BIBase.Entails _ _ own _ =>
      return {c with resources := ← short own}
  | Logic.Source.Body _ _ _ ss _ _ => headSite ss c
  | WriteBody _ _ _ ss _ _ => headSite ss c
  | WriteReturn _ _ _ ss _ _ => headSite ss c
  | _ => return c

private def required (c : Context) (ty : Lean.Expr) : String :=
  if ty.isAppOf ``Activation.Cleaning then "cpp_scope_cleanup or matching destructor contract"
  else if ty.isAppOf ``Activation.Body then "cpp_scope_step or matching call contract"
  else if ty.isAppOf ``Buffer.Runs then "cpp_vc_step, cpp_vc_if or checked loop annotation"
  else if ty.isAppOf ``Preserves then "cpp_vc_next with a witness"
  else if c.rule.isEmpty then "proof"
  else c.rule

private def describe (id : String) (g : MVarId) : MetaM Json := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let c ← source (context (← g.getTag)) ty
  let id := if c.route.isEmpty then id else c.route
  let mut path := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type) then
      path := path.push (toJson (← ppExpr (← instantiateMVars decl.type)).pretty)
  let target := (← ppExpr ty).pretty
  let need := if c.kind == "precondition" then target else required c ty
  return Json.mkObj [("id",toJson id),("class",toJson c.kind),("rule",toJson c.rule),
    ("required",toJson need),
    ("span",Json.mkObj [("first",toJson c.first),("last",toJson c.last)]),
    ("resources",toJson c.resources),("assumptions",Json.arr path),
    ("goal",toJson target)]

/-- Two source rules can leave the same route, even when their positions
differ. Reserve all original IDs before naming collisions in proof order.
Store just those names on the actual goals so solving a sibling does not
renumber the survivors. The source span and rule metadata stay intact. -/
private def indexed : TacticM (List (String × MVarId)) := do
  let mut used : Std.HashSet String := {}
  let mut next : Std.HashMap String Nat := {}
  let mut pending := #[]
  for g in ← getUnsolvedGoals do
    let c := context (← g.getTag)
    let key := if c.route.isEmpty then "root" else c.route
    if used.contains key then next := next.insert key 1
    used := used.insert key
    pending := pending.push (key,c,g)
  let mut out := []
  for (key,c,g) in pending do
    if let some start := next[key]? then
      -- Among one more candidate than reserved IDs at least one is free.
      for i in [start:start + used.size + 1] do
        let candidate := s!"{key}.goal{i}"
        if !used.contains candidate then
          used := used.insert candidate
          next := next.insert key (i+1)
          g.setTag ({c with route := candidate}.tag "sibling")
          out := (candidate,g) :: out
          break
    else
      out := (key,g) :: out
  return out.reverse

private def selectOne (goals : List (String × MVarId)) (key : String) : TacticM MVarId := do
  let exact := goals.filter (·.1 == key)
  let hits := if exact.isEmpty then goals.filter (·.1.endsWith ("." ++ key)) else exact
  match hits with
  | [(_,g)] => return g
  | [] => throwError "no open obligation {key}, available {goals.map Prod.fst}"
  | _ => throwError "ambiguous obligation {key}, focus an enclosing branch"

/-- Print a deterministic JSON summary. No goal is assigned. -/
elab "cpp_report" key:(str)? : tactic => do
  let goals ← indexed
  let rows ← match key with
    | none => goals.mapM (fun (k,g) => describe k g)
    | some k => do pure [← describe k.getString (← selectOne goals k.getString)]
  let result := Json.mkObj [("schema",toJson 1),("remaining",toJson goals.length),
    ("obligations",toJson rows)]
  logInfo m!"{result.compress}"

/-- Show a short version of one condition. `cpp_report` includes its full
type and hypotheses. -/
elab "cpp_goal " key:str : tactic => do
  let g ← selectOne (← indexed) key.getString
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let c ← source (context (← g.getTag)) ty
    let target := (← ppExpr ty).pretty 120
    let text := if target.length ≤ 240 then target else (target.take 240).toString ++ "…"
    logInfo m!"{c.kind} {c.first} – {c.last}, {required c ty}\n{c.resources}\n⊢ {text}"

/-- Elaborate just the named goal and replace it in place by any remaining
subgoals. Other obligations are still part of the original theorem. -/
elab "cpp_replay " key:str " => " action:tacticSeq : tactic => do
  let goals ← indexed
  let chosen ← selectOne goals key.getString
  let next ← evalTacticAt action chosen
  setGoals (goals.flatMap fun (_,g) => if g == chosen then next else [g])

end Theseus.Framework.VC
