import Theseus.Repairability.Search
import Theseus.Repairability.SymbolicReplay

/-! Paired trial executions suggest a symbolic continuation. Every proposed
    expression has to reduce to the checked continuation for an arbitrary
    integer before the emitted theorem can be accepted. -/
namespace Theseus.Repairability

structure Equation extends Probe where
  expression : String
  slope : Int
  intercept : Int
  required : Option Int
  deriving Repr, Lean.ToJson

structure SymbolicReport where
  nodes : Nat := 0
  depth : Nat := 0
  calls : Nat := 0
  cuts : List String := []
  rows : Array Equation := #[]
  single : Option Equation := none
  conflict : Option (Equation × Equation) := none
  deriving Repr, Lean.ToJson

private def SymbolicReport.cut (r : SymbolicReport) (what : String) :=
  if r.cuts.contains what then r else {r with cuts := what :: r.cuts}

namespace Symbolic

/-- Keep the original association and operand order for kernel reduction.
    The two result samples are only lookup keys for the proposed expression. -/
private abbrev Forms := List ((Int × Int) × String)

private def operand (forms : Forms) (a b : Int) : Option String :=
  if a == b then some s!"({a})" else forms.lookup (a,b)

private def record (forms : Forms) : State → State → Option Forms
  | .live (.binary i op rev :: _) (.num x :: .num y :: _) _,
    .live (.binary j op' rev' :: _) (.num x' :: .num y' :: _) _ => do
    guard (op == op' && i.ty == j.ty && rev == rev')
    if x == x' && y == y' then return forms
    guard (i.ty == .int && (op != "*" || x == x' || y == y'))
    let (a,b) := if rev then (x,y) else (y,x)
    let (c,d) := if rev then (x',y') else (y',x')
    let lo ← signedExpr op a b
    let hi ← signedExpr op c d
    guard (lo != hi)
    let text := s!"({← operand forms a c} {op} {← operand forms b d})"
    guard (text.length ≤ 4096)
    return ((lo,hi),text) :: forms
  | .live (.choose .. :: _) (a :: _) _, .live (.choose .. :: _) (b :: _) _
  | .live (.cast .. :: _) (a :: _) _, .live (.cast .. :: _) (b :: _) _
  | .live (.unary .. :: _) (a :: _) _, .live (.unary .. :: _) (b :: _) _ =>
    if a == b then some forms else none
  | _, _ => some forms

private def next (p : Program) (names : List String) (view : Lens)
    (s : State) : Option State := do
  guard ((view s).isNone && stable names s)
  (signedStep s).orElse fun _ => (successors p 0 s).1[0]?

private def trial (p : Program) (names : List String) (view : Lens) (w : Probe) :
    Nat → Nat → State → State → Forms → Nat × Option Equation
  | _, n, .final (.normal a), .final (.normal b), forms =>
    (n, do
      let slope := b-a
      guard (slope != 0)
      let expr ← forms.lookup (a,b)
      let diff := w.expected-a
      let required := if diff % slope == 0 then some (diff/slope) else none
      return ⟨{w with tail := List.replicate n 0},expr,slope,a,required⟩)
  | 0, n, _, _, _ => (n,none)
  | fuel+1, n, s, t, forms =>
    match record forms s t, next p names view s, next p names view t with
    | some known, some u, some v => trial p names view w fuel (n+1) u v known
    | _, _, _ => (n+1,none)

private def starts (p : Program) (names : List String) (view : Lens)
    (tests : List Interface.Test) (limits : Limits) (w : Probe) : Option (State × State) := do
  let q ← tests[w.idx]?
  let t ← walk p names view limits.arity q.start w.path
  let (_,resume) ← view t
  return (← resume (0,[]), ← resume (1,[]))

end Symbolic

def discoverSymbolic (p : Program) (editable : List String) (lens : Lens)
    (tests : List Interface.Test) (limits : Limits := {}) : SymbolicReport := Id.run do
  let scan := discover p editable tests limits (some lens) true
  let mut r : SymbolicReport :=
    {nodes := scan.nodes, depth := scan.depth, calls := scan.calls, cuts := scan.cuts}
  let mut known : Std.HashMap Key Equation := {}
  let mut seen : Std.HashSet (Nat × Key × Option Int) := {}
  for w in scan.reached do
    if r.nodes ≥ limits.nodes then return r.cut "nodes"
    let some (s,t) := Symbolic.starts p editable lens tests limits w
      | r := r.cut "invalid action"; continue
    let depth := limits.depth - w.path.length
    let fuel := min depth (limits.nodes - r.nodes)
    let (n,eq) := Symbolic.trial p editable lens w fuel 0 s t [((0,1),"n")]
    r := {r with nodes := r.nodes+n, depth := max r.depth (w.path.length+n)}
    let some a := eq
      | r := r.cut (if n < fuel then "unsupported continuation"
          else if n == depth then "depth" else "nodes"); continue
    let signature := (w.idx,w.key,a.required)
    if seen.contains signature then continue
    seen := seen.insert signature
    r := {r with rows := r.rows.push a}
    if a.required.isNone then return {r with single := some a}
    if let some b := known[w.key]? then
      if a.required != b.required then return {r with conflict := some (b,a)}
    else known := known.insert w.key a
  return r

private def symbolicHeader :=
  "import Spec\nimport Theseus.Repairability.SymbolicReplay\nimport Theseus.KernelEq\n\n" ++
  "namespace App\nopen Theseus.Repairability\n" ++
  "set_option maxRecDepth 16000\nset_option maxHeartbeats 25000000\n\n" ++
  "theorem result : Claim program := by\n  apply ruleOut\n  intro d\n"

private def symbolicLine (id : String) (a : Equation) (arity : Nat) :=
  s!"  have {id} := equation (arity := {arity}) (z := ({a.expected})) d {a.idx} " ++
  s!"{reprStr a.path} {reprStr a.tail} {reprStr a.key} (fun n => {a.expression}) " ++
  "(by intro n; run_tac Theseus.closeKernelEq `continuation)\n"

def symbolicSingleProof (a : Equation) (arity : Nat) :=
  symbolicHeader ++ symbolicLine "ha" a arity ++ "  omega\nend App\n"

def symbolicProof (a b : Equation) (arity : Nat) :=
  symbolicHeader ++ symbolicLine "ha" a arity ++ symbolicLine "hb" b arity ++ "  omega\nend App\n"

end Theseus.Repairability
