import Theseus.Framework.ScalarFlow
import Theseus.Framework.ScalarLaws
import Lean.Elab.ConfigEval.Instances

/-! Infer read-only loop annotations from an imported definition and an
    extensional result. All data from the analysis are proposals. The
    checked proof uses the original selected body, never a replacement. -/
namespace Theseus.Framework.Buffer.Scalar.Flow

open Lean Meta Elab Command ConfigEval.EvalExpr

private def fields (v : Lean.Expr) (name : Name) (arity : Nat) : MetaM (Array Lean.Expr) := do
  let v ← whnf v
  unless v.isAppOfArity name arity do throwError "expected {name} in loop proposal"
  return v.getAppArgs

private def pair {α β : Type} (a : Lean.Expr → MetaM α) (b : Lean.Expr → MetaM β)
    (e : Lean.Expr) : MetaM (α × β) := do
  let vs ← fields e ``Prod.mk 4
  return (← a vs[2]!, ← b vs[3]!)

/-- The plan is computed by reduction. Bound recursion by its own tree
    height, since the unreduced expression can be just a name. -/
private def valueHeight : Val → Nat
  | .var _ | .lit _ => 1
  | .op _ l r => max (valueHeight l) (valueHeight r) + 1

private def readValAt : Nat → Lean.Expr → MetaM Val
  | 0, _ => throwError "inconsistent value depth in loop proposal"
  | n+1, e => do
    let v ← whnf e
    if v.isAppOfArity ``Val.var 1 then return .var (← evalStringExpr v.appArg!)
    if v.isAppOfArity ``Val.lit 1 then return .lit (← evalIntExpr v.appArg!)
    let xs ← fields v ``Val.op 3
    return .op (← evalStringExpr xs[0]!) (← readValAt n xs[1]!) (← readValAt n xs[2]!)

private def readVal (e : Lean.Expr) : MetaM Val := do
  let h ← Lean.Meta.reduce (mkApp (mkConst ``valueHeight) e)
  readValAt (← evalNatExpr h) e

private def readStore (e : Lean.Expr) := evalListExpr (pair evalStringExpr readVal) e
private def readTests (e : Lean.Expr) := evalListExpr (pair readVal evalBoolExpr) e

private def readPath (e : Lean.Expr) : MetaM Path := do
  let a ← fields e ``Path.mk 3
  return ⟨← readTests a[0]!, ← readStore a[1]!, ← readTests a[2]!⟩

private def analyze (d : Ident) : CommandElabM Plan := liftTermElabM do
  let q ← Term.elabTermAndSynthesize (← `(infer (Definition.fn $d))) none
  withTransparency .all do
    let e ← whnf (← instantiateMVars q)
    if e.isAppOf ``Except.error then
      throwError "scalar analysis failed: {← evalStringExpr e.appArg!}"
    unless e.isAppOf ``Except.ok do throwError "expected a concrete scalar definition"
    let a ← fields e.appArg! ``Plan.mk 10
    return ⟨← evalStringExpr a[0]!, ← evalStringExpr a[1]!, ← evalStringExpr a[2]!,
      ← evalListExpr evalStringExpr a[3]!, ← readStore a[4]!, ← evalStringExpr a[5]!,
      ← evalStringExpr a[6]!, ← evalStringExpr a[7]!, ← evalListExpr readPath a[8]!,
      ← evalNatExpr a[9]!⟩

macro "scalar_sweep" : tactic =>
  `(tactic| repeat' first
    | apply halfDiff
    | apply (less (t := .bool))
    | apply (equal (t := .bool))
    | apply (different (t := .bool))
    | apply (greater (t := .bool))
    | apply (atMost (t := .bool))
    | apply (atLeast (t := .bool))
    | cpp_scalar_step)

macro "scalar_split " cond:term:arg : tactic =>
  `(tactic| (
    apply Run.branch $cond
    case' guard => scalar_sweep
    case' positive => intro; scalar_sweep
    case' negative => intro; scalar_sweep))

macro "scalar_arith " why:str : tactic =>
  `(tactic| first | omega | fail $why)

/-- Only the local slots representing independent coordinates survive in
    the induction state. The returned accumulator can be described by
    applying the postcondition to the current prefix. A returned guard
    endpoint instead constrains the result between the guard operands. -/
private structure Candidate where
  flow : Plan
  coordinates : List String
  fold : Bool
  deriving Inhabited

private def propose (p : Plan) : Except String Candidate := do
  let ids := p.locals.map Prod.fst
  unless ids.contains p.lo && ids.contains p.result do
    throw "need local induction variable and returned local"
  let fold := p.result != p.lo && p.result != p.hi
  let fields := if fold then ids.erase p.result else ids
  return ⟨p, fields, fold⟩

private def tuple (xs : List String) := "(" ++ String.intercalate ", " xs ++ ")"

private def coord (c : Candidate) (id : String) : Except String String := do
  let i := c.coordinates.idxOf id
  unless i < c.coordinates.length do throw s!"no induction coordinate for {id}"
  return "w" ++ String.join (List.replicate i ".2") ++
    (if i+1 == c.coordinates.length then "" else ".1")

private def number (c : Candidate) (xs : String) : Val → Except String String
  | .var id => if id == c.flow.len then pure (xs ++ ".length") else coord c id
  | .lit n => if n < 0 then throw "negative induction coordinate" else pure (toString n)
  | .op op x y => do
    unless ["+", "-", "/", "*", "%"].contains op do throw s!"unsupported induction operation {op}"
    return "(" ++ (← number c xs x) ++ " " ++ op ++ " " ++ (← number c xs y) ++ ")"

private def values (c : Candidate) (store : List (String × Val)) : Except String String := do
  return tuple (← c.coordinates.mapM fun id => do
    let some v := store.lookup id | throw s!"missing post-state for {id}"
    number c "c.xs" v)

private def annotation (c : Candidate) : Except String String := do
  let p := c.flow
  let l ← coord c p.lo
  let r ← number c "xs" (.var p.hi)
  let base := if c.fold then l ++ " ≤ " ++ r else
    l ++ " ≤ objective xs key ∧ objective xs key ≤ " ++ r
  let valid := if p.hi == p.len then base else base ++ " ∧ " ++ r ++ " ≤ xs.length"
  let ty := String.intercalate " × " (c.coordinates.map fun _ => "Nat")
  let ints := p.locals.map Prod.fst -- local bindings precede the parameters
  let order := ints.reverse ++ (p.params.erase p.ptr).reverse
  let slots ← order.mapM fun id => do
    if id == p.arg then return "key"
    if c.fold && id == p.result then return "objective (xs.take " ++ l ++ ") key"
    number c "xs" (.var id)
  return String.intercalate "\n" [
    "def inferred (xs : List Int) (key : Int) : Loop (" ++ ty ++ ") where",
    "  valid w := " ++ valid,
    "  slots _ := " ++ toString p.slots,
    "  locals w := [" ++ String.intercalate ", " slots ++ "]",
    "  rank w := " ++ r ++ " - " ++ l]

private def accesses : Val → List Val
  | .op "[]" _ i => [i]
  | .op _ a b => accesses a ++ accesses b
  | _ => []

private def value (c : Candidate) : Val → Except String String
  | .op "[]" _ i => return "c.xs[" ++ (← number c "c.xs" i) ++ "]"
  | .var id => if id == c.flow.arg then pure "key" else return "(↑" ++ (← coord c id) ++ " : Int)"
  | x => return "(↑" ++ (← number c "c.xs" x) ++ " : Int)"

private def predicate (c : Candidate) (v : Val) : Except String String := do
  let .op op l r := v | throw "expected a path comparison"
  let symbol ← match op with
    | "==" => pure "="
    | "!=" => pure "≠"
    | "<" => pure "<"
    | ">" => pure ">"
    | "<=" => pure "≤"
    | ">=" => pure "≥"
    | _ => throw s!"no checked comparison rule for {op}"
  return "(" ++ (← value c l) ++ " " ++ symbol ++ " " ++ (← value c r) ++ ")"

private def indent (lines : List String) := lines.map ("  " ++ ·)

private def closeStep (c : Candidate) (q : Path) : Except String (List String) := do
  let next ← values c q.values
  let step := "refine ⟨" ++ next ++ ", by (try dsimp); first | omega | (unfold objective at *; omega) | fail \"invariant preservation\", " ++
    "by (try dsimp); first | omega | (unfold objective at *; omega) | fail \"strict decrease\", ?_, rfl⟩"
  if !c.fold then return [step, "rfl"]
  return [step, "unfold objective", "first | rw [countStep _ _ inRange] | (rw [countPStep _ _ inRange]; simp only [decide_eq_true_eq])",
    "split <;> first | contradiction | rfl | (exfalso; omega) | fail \"prefix update disagrees with the path\""]

/-- Rebuild the branch tree from the substituted paths. Each recursive
    call consumes a comparison. Both sides must have at least one path. -/
private def discharge (c : Candidate) : Nat → List Path → Except String (List String)
  | 0, _ => throw "path depth limit"
  | fuel+1, paths => do
    if let [q] := paths then
      unless q.resolved.isEmpty do throw "uncovered path"
      return ["scalar_sweep"] ++ (← closeStep c q)
    let some ((test,_) :: _) := paths.head?.map (·.resolved) | throw "no common guard"
    let mut yes := []
    let mut no := []
    for q in paths do
      let (v,b) :: tail := q.resolved | throw "unbalanced paths"
      unless v == test do throw "paths disagree on the branch operand"
      let rest := {q with resolved := tail}
      if b then yes := rest :: yes else no := rest :: no
    unless !yes.isEmpty && !no.isEmpty do throw "incomplete guard alternatives"
    let mut lines := []
    let cond ← predicate c test
    for (index,j) in (accesses test).eraseDups.zipIdx do
      let i ← number c "c.xs" index
      let h := "inside" ++ toString j
      lines := lines ++ ["have " ++ h ++ " : " ++ i ++ " < c.xs.length := by scalar_arith \"array index bound\"",
        "have hit" ++ toString j ++ " : c.xs[" ++ i ++ "]? = some c.xs[" ++ i ++ "] := List.getElem?_eq_getElem " ++ h]
      if !c.fold then
        let cut := "have cut : " ++ i ++ " < objective c.xs key ↔ "
        let byOrder := ["    unfold objective",
          "    rw [← partitionAt _ _ ordered (by simp only [decide_eq_true_eq]; intros; omega) _ " ++ h ++ "]",
          "    simp only [decide_eq_false_iff_not] <;> omega"]
        lines := lines ++ ["have ordered : c.xs.Pairwise (· ≤ ·) := by first | assumption | exact domain.2 | exact domain.1 | fail \"monotonicity requires a sorted view\"",
          "first", "  | " ++ cut ++ cond ++ " := by"] ++ indent byOrder ++
          ["  | " ++ cut ++ "¬ " ++ cond ++ " := by"] ++ indent byOrder ++
          ["  | fail \"the result predicate must partition the observed comparison at the read index\""]
    return lines ++ ["scalar_sweep", "scalar_split " ++ cond, "case positive =>"] ++
      indent (← discharge c fuel yes.reverse) ++ ["case negative =>"] ++
      indent (← discharge c fuel no.reverse)

private def propagate (c : Candidate) : Except String (List String) := do
  let p := c.flow
  let l ← coord c p.lo
  let mut lines := ["intro w valid progress"]
  if c.fold then
    lines := lines ++ ["have inRange : " ++ l ++ " < c.xs.length := by scalar_arith \"array index bound\"",
      "have small : objective (c.xs.take " ++ l ++ ") key ≤ " ++ l ++ " := by",
      "  unfold objective", "  first | apply countPrefix | apply countPPrefix"]
  return lines ++ (← discharge c 128 p.paths)

private def proof (c : Candidate) : Except String String := do
  let p := c.flow
  let start ← values c p.locals
  let mut exit := ["intro w valid done"]
  if c.fold then
    exit := exit ++ ["have atEnd : " ++ (← coord c p.lo) ++ " = c.xs.length := by omega",
      "cpp_scalar_run", "rw [atEnd, List.take_length]"]
  else exit := exit ++ ["cpp_scalar_run"]
  let actions := [
    "cpp_scalar_enter selected",
    "intro c key domain room",
    "unfold allowed at domain",
    "have bounded : objective c.xs key ≤ c.xs.length := by",
    "  unfold objective",
    "  first | apply countBound | apply countPBound | apply List.findIdx_le_length | omega",
    "have arity : (layout c.base c.xs.length key).length = " ++ toString p.params.length ++ " := rfl",
    "cpp_scalar_body", "cpp_scalar_run",
    "cpp_scalar_loop (inferred c.xs key) " ++ start,
    "all_goals simp only [inferred]",
    "· scalar_arith \"invariant initialization\"",
    "· intro w valid", "  scalar_sweep", "·"] ++ indent (← propagate c) ++ ["·"] ++ indent exit
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in", "set_option maxHeartbeats 4000000 in",
    "theorem correct : spec := by"] ++ indent actions)

initialize registerTraceClass `Theseus.scalar.infer

private def atSource (info : SourceInfo) (s : Syntax) : Syntax :=
  match s with
  | .node _ kind args =>
    .node info kind (args.attach.map fun child => atSource info child.val)
  | other => other.setInfo info
termination_by sizeOf s
decreasing_by
  apply Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem child.property)
  simp +arith

/-- All generated identifiers are fixed or positional. Source IDs and
    user input are never spliced as strings into the tactic script. -/
private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.scalar.infer] "{s}"
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok cmd => elabCommand (atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "scalar proof construction failed: {msg}\n{s}"

private def requirePlan {α : Type} (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "scalar inference stopped: {msg}"

elab "cpp_readonly " prog:ident key:str " requires " pre:term:arg " ensures " post:term:arg : command => do
  let selected := mkIdent `selected
  let layout := mkIdent `layout
  let allowed := mkIdent `allowed
  let objective := mkIdent `objective
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let p ← analyze selected
  let c ← requirePlan (propose p)
  let args := p.params.map fun id =>
    if id == p.ptr then ".ptr a" else if id == p.len then ".int n" else ".int x"
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  elabCommand (← `(def $objective : List Int → Int → Nat := $post))
  emit ("def layout : Layout Int := layoutOf selected fun a n x => [" ++ String.intercalate ", " args ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Contract $prog $key $layout $allowed (fun _ => $n)
    (fun xs x => $objective xs x)))
  emit (← requirePlan (annotation c))
  emit (← requirePlan (proof c))

end Theseus.Framework.Buffer.Scalar.Flow

namespace Theseus.Framework.Buffer.Scalar.Flow
open Lean Elab Command

/-- The terminal scaffold provides selected, layout, allowed, objective and
    spec. Expose the same proof plan to authors as ordinary editable Lean.
    The preview alone provides no evidence for any generated condition. -/
elab "cpp_readonly_plan " sel:ident : command => do
  let candidate ← requirePlan (propose (← analyze sel))
  let inv ← requirePlan (annotation candidate)
  let script ← requirePlan (proof candidate)
  logInfo m!"{(Json.mkObj [("candidate",toJson inv), ("script",toJson script)]).compress}"

elab "cpp_readonly_prove " sel:ident : command => do
  let candidate ← requirePlan (propose (← analyze sel))
  emit (← requirePlan (annotation candidate))
  emit (← requirePlan (proof candidate))

end Theseus.Framework.Buffer.Scalar.Flow
