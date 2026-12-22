import Theseus.Framework.MutableCall
import Theseus.Framework.MutableFlow
import Theseus.Framework.MutableVC
import Theseus.Framework.ScalarLaws
import Lean.Elab.ConfigEval.Instances

/-! Construct proof scripts from a symbolic pass over the selected function.
    Slots, locals and writes are inferred. Every access and scalar operation
    is checked separately against the actual imported command. -/
namespace Theseus.Framework.Buffer.Mutable

def allCells (_ : List Int) (_ : Int) (_ : Nat) : Prop := True

def outside (mayWrite : List Int → Int → Nat → Prop) (xs : List Int) (k : Int)
    (a : List Int) : Prop :=
  Each a (fun i v => ¬ mayWrite xs k i → v = cell xs i)

theorem exchange {a xs : List Int} {i j : Nat} (perm : a.Perm xs)
    (hi : i < a.length) (hj : j < a.length) :
    ((a.set i (cell a j)).set j (cell a i)).Perm xs :=
  (perm_exchange hi hj).trans perm

macro "mut_prefix" : tactic =>
  `(tactic| solve
    | (rw [filter_take_succ]
       try rw [take_set_append]
       all_goals grind only)
    | grind only [List.take_of_length_le])

macro "mut_pure" : tactic =>
  `(tactic| (
    try simp only [List.length_set, List.length_reverse, List.take_zero,
      List.filter_nil, allCells, not_true_eq_false, false_implies, and_true, true_and]
    repeat' first
      | assumption | rfl | trivial
      | apply And.intro
      | (refine ⟨_, rfl, ?_⟩)
      | exact List.Perm.refl _
      | (apply exchange; all_goals first | assumption | omega)
      | (apply pairwise; mut_pointwise)
      | (unfold Each; mut_pointwise)
      | (apply cell_ext
         · simp only [List.length_reverse]; omega
         · mut_pointwise)
      | apply congrArg Value.num
      | omega
      | (simp (disch := omega) only [cell_set, ↓reduceIte] at *; omega)
      | (mut_instances; mut_prefix)))

/-- Keep the write-set check attached to the actual computed destination,
    even for a self-assignment. The contract also checks the final frame. -/
def Within (allows : Nat → Prop) (j : Nat) := allows j

theorem checkedWrite {p : Program} {c : Input} {env : Env} {ys : List Int} {e l r : Expr}
    {i h : Info} {x y z : Int} {n j : Nat} {Q : PostState} {ss : List Stmt}
    (allows : Nat → Prop) (rhs : Read p c env ys e (.num y))
    (ptr : Read p c env ys l (.ptr c.base)) (idx : Read p c env ys r (.num z))
    (nonnegative : z = ↑j) (index : ys[j]? = some x) (_permission : Within allows j)
    (rest : Runs p c env n (ys.set j y) ss Q) :
    Runs p c env n ys (.eval (.binary i "=" (.binary h "[]" l r) e)::ss) Q :=
  Buffer.Runs.write rhs ptr idx nonnegative index rest

macro "mut_sweep " rights:ident xs:term:arg k:term:arg : tactic =>
  `(tactic| repeat' first
    | apply Runs.returnInt
    | apply Runs.returnVoid
    | apply (Scalar.equal (t := .bool))
    | apply (Scalar.different (t := .bool))
    | apply (Scalar.greater (t := .bool))
    | apply (Scalar.atMost (t := .bool))
    | apply (Scalar.atLeast (t := .bool))
    | apply checkedWrite ($rights $xs $k)
    | (unfold Within $rights; first | trivial | omega | mut_pointwise)
    | cpp_range_command
    | cpp_range_read_step
    | (apply cell_eq; try simp only [List.length_set])
    | cpp_range_pure)

namespace Flow
open Lean Meta Elab Command Tactic ConfigEval.EvalExpr

/-- Diagnose the first unsolved execution premise before generating the
    next control-flow step. This keeps its path, hypotheses and location. -/
elab "mut_ready " stage:str : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← getMainTarget)).headBeta
  let expected := if stage.getString == "successor" then ``Exists else ``Buffer.Runs
  unless target.isAppOf expected do
    let why := if target.isAppOf ``Within then "write outside modifies"
      else if target.isAppOf ``Logic.Fits then "signed arithmetic bound"
      else if target.isAppOf ``LT.lt then "index or allocation bound"
      else "execution premise"
    throwTacticEx `cpp_mutable goal m!"unproved {why} before {stage.getString}"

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

private def readVal (e : Lean.Expr) : MetaM Val := do
  let h ← Lean.Meta.reduce (mkApp (mkConst ``valueHeight) e)
  readValAt (← evalNatExpr h) e

private def readStore (e : Lean.Expr) := evalListExpr (pair evalStringExpr readVal) e
private def readTests (e : Lean.Expr) := evalListExpr (pair readVal evalBoolExpr) e

private def readPath (e : Lean.Expr) : MetaM Path := do
  let a ← fields e ``Path.mk 3
  return ⟨← readTests a[0]!, ← readStore a[1]!, ← evalListExpr (pair readVal readVal) a[2]!⟩

private def optional {α : Type} (read : Lean.Expr → MetaM α) (e : Lean.Expr) : MetaM (Option α) := do
  let v ← whnf e
  if v.isAppOf ``Option.none then return none
  return some (← read (← fields v ``Option.some 2)[1]!)

private def analyzeWith (label : String) (d : Ident) (many : Bool) : CommandElabM Plan := liftTermElabM do
  let t ← if many then `(discoverScalars (Definition.fn $d)) else `(discover (Definition.fn $d))
  let q ← Term.elabTermAndSynthesize t none
  withTransparency .all do
    let e ← whnf (← instantiateMVars q)
    if e.isAppOf ``Except.error then
      throwError "{label} analysis failed: {← evalStringExpr e.appArg!}"
    unless e.isAppOf ``Except.ok do throwError "expected a concrete mutable definition"
    let a ← fields e.appArg! ``Plan.mk 9
    return ⟨← evalListExpr evalStringExpr a[0]!, ← evalStringExpr a[1]!,
      ← evalStringExpr a[2]!, ← optional evalStringExpr a[3]!, ← readStore a[4]!,
      ← readVal a[5]!, ← evalListExpr readPath a[6]!, ← evalNatExpr a[7]!,
      ← optional readVal a[8]!⟩

def analyzePlan (label : String) (d : Ident) : CommandElabM Plan :=
  analyzeWith label d false

/-- Read-only discovery may bind additional scalar parameters. -/
def analyzeScalars (label : String) (d : Ident) : CommandElabM Plan :=
  analyzeWith label d true

/-- A local that can receive general signed data cannot be used as a
    natural coordinate. Propagate this fact along loop-carried copies. -/
private def signed (ids : List String) : Val → Bool
  | .var id => ids.contains id
  | .read .. => true
  | .lit n => n < 0
  | .op _ l r => signed ids l || signed ids r

private structure Coordinates where
  plan : Plan
  ids : List String
  ints : List String
  deriving Inhabited

private def coordinates (p : Plan) : Coordinates := Id.run do
  let ids := p.locals.map Prod.fst
  let mut ints := p.arg.toList
  for _ in ids do
    for (id,v) in p.locals ++ p.paths.flatMap (·.values) do
      if !ints.contains id && signed ints v then ints := id :: ints
  return ⟨p, ids, ints⟩

private def Coordinates.types (c : Coordinates) :=
  c.ids.map fun i => if c.ints.contains i then "Int" else "Nat"

private def field (c : Coordinates) (id : String) : Except String String := do
  let i := c.ids.idxOf id
  unless i < c.ids.length do throw "unknown loop coordinate"
  return "s" ++ String.join (List.replicate (i+1) ".2") ++
    (if i+1 == c.ids.length then "" else ".1")

private def out (c : Coordinates) (arrays : Array String) (asInt : Bool) :
    Val → Except String String
  | .var id => do
    let v ← if id == c.plan.len then pure "xs.length"
      else if some id == c.plan.arg then pure "key" else field c id
    if asInt && !c.ints.contains id then return "(↑" ++ v ++ " : Int)"
    if !asInt && c.ints.contains id then throw "signed index needs a conversion proof"
    return v
  | .lit n => pure ("(" ++ toString n ++ ")")
  | .op op x y => do
    unless ["+", "-", "*", "/", "%"].contains op do throw "unsupported scalar result"
    return "(" ++ (← out c arrays asInt x) ++ " " ++ op ++ " " ++ (← out c arrays asInt y) ++ ")"
  | .read version i => do
    let some a := arrays[version]? | throw "invalid array version"
    return "(cell " ++ a ++ " " ++ (← out c arrays false i) ++ ")"

private def versions (c : Coordinates) (writes : List (Val × Val)) : Except String (Array String) := do
  let mut vs := #["s.1"]
  for (i,v) in writes do
    vs := vs.push ("(" ++ vs.back! ++ ".set " ++ (← out c vs false i) ++ " " ++ (← out c vs true v) ++ ")")
  return vs

private def state (c : Coordinates) (vs : Array String) (values : List (String × Val)) :
    Except String String := do
  let args ← values.mapM fun (id,v) => out c vs (c.ints.contains id) v
  return "(" ++ String.intercalate ", " (vs.back! :: args) ++ ")"

private def annotation (c : Coordinates) : Except String String := do
  let p := c.plan
  unless !c.ids.isEmpty do throw "expected at least one loop coordinate"
  let ty := String.intercalate " × " ("List Int" :: c.types)
  let args := String.intercalate " " ("xs" :: "key" :: "s.1" :: (← c.ids.mapM (field c)))
  let order := c.ids.reverse ++ (p.params.erase p.ptr).reverse
  let bindings ← order.mapM fun id => out c #[] true (.var id)
  return String.intercalate "\n" [
    "def inferred (xs : List Int) (key : Int) : Loop (" ++ ty ++ ") where",
    "  valid s := s.1.length = xs.length ∧ outside writes xs key s.1 ∧ inv " ++ args,
    "  slots _ := " ++ toString p.slots,
    "  locals s := [" ++ String.intercalate ", " bindings ++ "]",
    "  data s := s.1",
    "  rank s := measure " ++ args]

private def predicate (c : Coordinates) (vs : Array String) (v : Val) : Except String String := do
  let .op op l r := v | throw "expected a path comparison"
  let symbol ← match op with
    | "==" => pure "="
    | "!=" => pure "≠"
    | "<" => pure "<"
    | ">" => pure ">"
    | "<=" => pure "≤"
    | ">=" => pure "≥"
    | _ => throw s!"no checked comparison rule for {op}"
  return "(" ++ (← out c vs true l) ++ " " ++ symbol ++ " " ++ (← out c vs true r) ++ ")"

private def indent (lines : List String) := lines.map ("  " ++ ·)

private def closeStep (c : Coordinates) (q : Path) : Except String (List String) := do
  let next ← state c (← versions c q.writes) q.values
  return ["refine ⟨" ++ next ++ ", ?_, ?_, ?_, rfl, rfl⟩",
    "· mut_pure", "· (try dsimp only); first | omega | fail \"strict decrease\"",
    "· first | rfl | (repeat rw [predIndex (by omega)] <;> try rfl)"]

/-- Rebuild the branch tree from the substituted paths. Each recursive
    call consumes a comparison. Both sides must have at least one path. -/
private def discharge (c : Coordinates) : Nat → List Path → Except String (List String)
  | 0, _ => throw "path depth limit"
  | fuel+1, paths => do
    if let [q] := paths then
      unless q.tests.isEmpty do throw "uncovered path"
      return ["mut_sweep writes xs key", "mut_ready \"successor\""] ++ (← closeStep c q)
    let some ((test,_) :: _) := paths.head?.map (·.tests) | throw "no common guard"
    let mut yes := []
    let mut no := []
    for q in paths do
      let (v,b) :: tail := q.tests | throw "unbalanced paths"
      unless v == test do throw "paths disagree on the branch operand"
      let rest := {q with tests := tail}
      if b then yes := rest :: yes else no := rest :: no
    unless !yes.isEmpty && !no.isEmpty do throw "incomplete guard alternatives"
    let some head := paths.head? | throw "empty paths"
    let cond ← predicate c (← versions c head.writes) test
    return ["mut_sweep writes xs key", "mut_ready \"branch\"", "apply Runs.branch " ++ cond, "case guard => mut_sweep writes xs key",
      "case positive =>", "  intro"] ++ indent (← discharge c fuel yes.reverse) ++
      ["case negative =>", "  intro"] ++ indent (← discharge c fuel no.reverse)

private def proof (c : Coordinates) : Except String String := do
  let p := c.plan
  let start ← state c #["xs"] p.locals
  let actions := [
    "apply Mutable.implement selected (by decide) (by decide)",
    "intro c xs key len dom room", "unfold allowed at dom",
    "have arity : (layout c.base xs.length key).length = " ++ toString p.params.length ++ " := rfl",
    "refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩",
    "mut_sweep writes xs key", "mut_ready \"loop\"", "cpp_range_loop (inferred xs key) " ++ start,
    "all_goals simp only [inferred, inv, measure, outside, writes, allCells]",
    "· mut_unpack", "  mut_pure",
    "· intro s valid", "  mut_unpack", "  mut_sweep writes xs key",
    "· intro s valid progress", "  mut_unpack"] ++ indent (← discharge c 128 p.paths) ++
    ["· intro s valid done", "  mut_unpack", "  mut_sweep writes xs key",
     "  all_goals simp only [result, outside, writes, allCells]", "  all_goals mut_pure"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in",
    "set_option maxHeartbeats 6000000 in", "theorem correct : spec := by"] ++ indent actions)

initialize registerTraceClass `Theseus.mutable.infer

def atSource (info : SourceInfo) (s : Syntax) : Syntax :=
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
  trace[Theseus.mutable.infer] "{s}"
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok cmd => elabCommand (atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "mutable proof construction failed: {msg}\n{s}"

private def requirePlan {α : Type} (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "mutable inference stopped: {msg}"

private def bind (name : Ident) (arg : Term) (types : List String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `term (String.intercalate " → " types) with
  | .ok ty => elabCommand (← `(def $name : $(⟨ty⟩) := $arg))
  | .error msg => throwError "contract type construction failed: {msg}"

elab "cpp_mutable " prog:ident key:str " requires " pre:term:arg
    " modifies " frame:term:arg " ensures " post:term:arg
    " invariant " keep:term:arg " decreases " dec:term:arg : command => do
  let selected := mkIdent `selected
  let layout := mkIdent `layout
  let allowed := mkIdent `allowed
  let writes := mkIdent `writes
  let result := mkIdent `result
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let p ← analyzePlan "mutable" selected
  let c := coordinates p
  let args := p.params.map fun id =>
    if id == p.ptr then ".ptr a" else if id == p.len then ".int n" else ".int x"
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  elabCommand (← `(def $writes : List Int → Int → Nat → Prop := $frame))
  elabCommand (← `(def $result : Post := $post))
  let types := ["List Int", "Int", "List Int"] ++ c.types
  bind (mkIdent `inv) keep (types ++ ["Prop"])
  bind (mkIdent `measure) dec (types ++ ["Nat"])
  emit ("def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n x => [" ++
    String.intercalate ", " args ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Contract $prog $key $layout $allowed $n
    (fun xs k a v => outside $writes xs k a ∧ $result xs k a v)))
  emit (← requirePlan (annotation c))
  emit (← requirePlan (proof c))

end Flow
end Theseus.Framework.Buffer.Mutable
