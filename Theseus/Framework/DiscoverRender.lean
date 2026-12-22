import Theseus.Framework.DiscoverSearch
import Theseus.Framework.DiscoverResidue
import Theseus.Framework.DiscoverLoop
import Theseus.Framework.DiscoverOps
import Theseus.Framework.DiscoverCut
import Theseus.Framework.DiscoverPost

/-! Render a positional state from the inference space. Only fixed tokens,
    numeric literals and projection positions enter the generated text. -/
namespace Theseus.Framework.Buffer.Discovery
open Mutable.Flow Linear

namespace Space

/-- A single key retains its scalar type. Larger signatures index their
    extra arguments in declaration order, independent of the pointer and
    length positions. These coordinates are never local bindings. -/
def keyType (p : Plan) : String :=
  if p.scalarIds.length ≤ 1 then "Int" else "(Fin " ++ toString p.scalarIds.length ++ " → Int)"

def selectKey (p : Plan) (arg id : String) : String :=
  if p.scalarIds.length ≤ 1 then arg else "(" ++ arg ++ " " ++ toString (p.scalarIds.idxOf id) ++ ")"

def coordinate (s : Space) (id : String) (asInt : Bool := true) : Except String String := do
  let i := s.ids.idxOf id
  unless i < s.ids.length do throw "unknown scalar"
  let t := if i == 0 then "xs.length"
    else if i == 1 || s.plan.scalarIds.contains id then selectKey s.plan "key" id
    else "s" ++ String.join (List.replicate (i-1) ".2") ++
      (if i+1 == s.ids.length - (s.plan.scalarIds.length - 1) then "" else ".1")
  if !asInt && s.signed.contains id then return "(" ++ t ++ ".toNat)"
  return if asInt && !s.signed.contains id then "(↑" ++ t ++ " : Int)" else t

def expression (s : Space) (history : Array String) (asInt : Bool) : Val → Except String String
  | .var name => s.coordinate name asInt
  | .lit z => pure ("(" ++ toString z ++ ")")
  | .read ver i => do
    let some a := history[ver]? | throw "unavailable array version"
    return "(cell " ++ a ++ " " ++ (← s.expression history false i) ++ ")"
  | .op op l r => do
    if op == "/" then
      let z := "((" ++ (← s.expression history false l) ++ " : Nat) / " ++
        (← s.expression history false r) ++ ")"
      return if asInt then "(↑" ++ z ++ " : Int)" else z
    let sym ← match op with
      | "==" => pure "="
      | "!=" => pure "≠"
      | "<=" => pure "≤"
      | ">=" => pure "≥"
      | "<" | ">" | "+" | "-" | "*" => pure op
      | _ => throw "expression outside discovery grammar"
    return "(" ++ (← s.expression history asInt l) ++ " " ++ sym ++ " " ++ (← s.expression history asInt r) ++ ")"

def state (s : Space) (origin : String) (q : Path) : Except String (Array String × String) := do
  let mut versions := #[origin]
  for (i,x) in q.writes do
    versions := versions.push ("(" ++ versions.back! ++ ".set " ++ (← s.expression versions false i) ++
      " " ++ (← s.expression versions true x) ++ ")")
  let values ← q.values.mapM fun (id,v) => s.expression versions (s.signed.contains id) v
  return (versions, "(" ++ String.intercalate ", " (versions.back! :: values) ++ ")")

def render (s : Space) (proposal : Proposal) (extra : List String) : Except String String := do
  let cols := (← s.ids.mapM fun id => s.coordinate id) ++ ["(↑(observation xs key) : Int)"]
  let p := s.plan
  let localIds := (s.ids.drop 2).filter fun id => !p.scalarIds.contains id
  let types := localIds.map (fun id => if s.signed.contains id then "Int" else "Nat")
  let ty := String.intercalate " × " ("List Int" :: types)
  let measure := fun (f : Form) => "(" ++ f.showAs cols ++ " : Int).toNat"
  let (range,rank) := match proposal.second with
    | none => ("Nat",measure proposal.rank)
    | some f => ("(Nat × Nat)","(" ++ measure proposal.rank ++ ", " ++ measure f ++ ")")
  let fixed := ["s.1.length = xs.length"] ++
    (if p.scalarIds.length ≤ 1 then ["outside writes xs key s.1"] else [])
  if p.scalarIds.length > 1 && !p.paths.all (·.writes.isEmpty) then
    throw "multiple scalar inputs require a read-only proof"
  let immutable := if p.paths.all (·.writes.isEmpty) then ["s.1 = xs"] else []
  let rows := proposal.invariant.map fun a => "(" ++ a.showAs cols ++ " ≤ (0 : Int))"
  let residues := s.residues.map fun (f,m) => "(" ++ f.showAs cols ++ " % (" ++ toString m ++ " : Int) = 0)"
  let ok := String.intercalate " ∧\n    " (fixed ++ immutable ++ rows ++ residues ++ extra)
  let order := localIds.reverse ++ (p.params.erase p.ptr).reverse
  let slots ← order.mapM fun id => s.coordinate id
  let active ← s.expression #["s.1"] true p.guard
  return String.intercalate "\n" [
    "def inferred (xs : List Int) (key : " ++ keyType p ++ ") : Discovery (" ++ ty ++ ") " ++ range ++ " where",
    "  valid s := " ++ ok,
    "  slots _ := " ++ toString p.slots,
    "  locals s := [" ++ String.intercalate ", " slots ++ "]",
    "  data s := s.1",
    "  active s := " ++ active,
    "  dec s := inferInstanceAs (Decidable " ++ active ++ ")",
    "  rank s := " ++ rank]

private def indent (xs : List String) := xs.map ("  " ++ ·)

/-- Cast a predecessor back to the signed expression used by the actual
    store or binding. No subtraction is simplified without a proof. -/
private def subtractions : Val → List (Val × Val)
  | .op "-" l r => (l,r) :: (subtractions l ++ subtractions r)
  | .op _ l r => subtractions l ++ subtractions r
  | .read _ i => subtractions i
  | _ => []

private def finish (s : Space) (path : Path) : Except String (List String) := do
  let (versions,next) ← s.state "s.1" path
  let mut rewrite := []
  let mut pairs := []
  for (id,v) in path.values do
    unless s.signed.contains id do pairs := pairs ++ subtractions v
  for (a,b) in pairs.eraseDups do
    let x ← s.expression versions false a
    let y ← s.expression versions false b
    let lhs ← s.expression versions true (.op "-" a b)
    rewrite := rewrite ++ ["  try rw [show " ++ lhs ++ " = ↑(" ++
      x ++ " - " ++ y ++ ") by omega]"]
  let env := if rewrite.isEmpty then ["· rfl"] else ["·"] ++ rewrite ++ ["  try rfl"]
  return ["mut_ready \"successor\"", "refine ⟨" ++ next ++ ", ?_, ?_, ?_, rfl, ?_⟩",
    "· discovery_pure", "· cpp_discover_rank"] ++ env ++
      ["· first | rfl | (dsimp only; repeat' first | rfl | omega | congr 1)"]

private def discharge (s : Space) : Nat → List Path → Except String (List String)
  | 0, _ => throw "branch proof budget"
  | fuel+1, paths => do
    let q :: _ := paths | throw "empty branch"
    let steps := ["discover_steps writes xs key"]
    if paths.length == 1 then
      unless q.tests.isEmpty do throw "incomplete branch"
      return steps ++ (← finish s q)
    let (v,_) :: _ := q.tests | throw "mismatched guards"
    let mut yes := []
    let mut no := []
    for path in paths do
      let (cond,b) :: tail := path.tests | throw "mismatched depths"
      unless cond == v do throw "different comparisons"
      let rest := {path with tests := tail}
      if b then yes := rest :: yes else no := rest :: no
    let (vs,_) ← s.state "s.1" q
    let guard ← s.expression vs true v
    let mut cuts := []
    if s.observed then
      if let some (idx,below) := access v then
        let j ← s.expression vs false idx
        let sign := if below then "" else "¬ "
        cuts := ["have inBounds : " ++ j ++ " < xs.length := by omega",
          "have aligned : " ++ j ++ " < observation xs key ↔ " ++ sign ++ guard ++ " := by",
          "  unfold observation",
          "  discovery_cut_align (show s.1 = xs by assumption) (by assumption) inBounds"]
    return steps ++ ["mut_ready \"branch\""] ++ cuts ++ ["apply Runs.branch " ++ guard,
      "case guard => discover_steps writes xs key", "case positive =>", "  intro"] ++
      indent (← discharge s fuel yes.reverse) ++ ["case negative =>","  intro"] ++
      indent (← discharge s fuel no.reverse)

def proof (s : Space) (points : List String) : Except String String := do
  let p := s.plan
  let (_,start) ← s.state "xs" ⟨[],p.locals,[]⟩
  let simpSet := String.intercalate ", " (["outside","writes","allCells"] ++ points)
  let actions := [
    "apply Mutable.implement selected (by decide) (by decide)",
    "intro c xs key len dom room", "unfold allowed at dom"] ++
    (if s.observed then ["have limited : observation xs key ≤ xs.length := by discovery_cut_bound observation"] else []) ++ [
    "have arity : (layout c.base xs.length key).length = " ++ toString p.params.length ++ " := rfl",
    "refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩",
    "discover_steps writes xs key", "mut_ready \"loop\"",
    "apply Runs.discover (inferred xs key) " ++ start,
    "all_goals try rfl",
    "all_goals simp only [inferred, " ++ simpSet ++ "]",
    "· mut_unpack", "  discovery_pure",
    "· intro s valid", "  mut_unpack", "  discover_steps writes xs key",
    "· intro s valid active", "  mut_unpack"] ++ indent (← s.discharge 128 p.paths) ++
    ["· intro s valid stopped", "  mut_unpack", "  discover_steps writes xs key"] ++
    (if s.observed then ["  all_goals try unfold observation at *"] else []) ++ [
     "  all_goals try simp only [result, outside, writes, allCells]", "  all_goals discovery_pure"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in",
    "set_option maxHeartbeats 6000000 in", "theorem correct : spec := by"] ++ indent actions)

end Space
end Theseus.Framework.Buffer.Discovery
