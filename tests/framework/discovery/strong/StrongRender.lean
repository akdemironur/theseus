import StrongSteps

/-! Replay a tree of symbolic updates with the read-only rules. Only the
    selected read-only plan, its projected post and numeric positions drive
    the rendering. No source names or user terms are parsed as tactics. -/
namespace Theseus.Framework.Buffer.Discovery.Space
open Mutable.Flow

private def indent (lines : List String) := lines.map ("  " ++ ·)

private def splitPaths (paths : List Path) (guard : Val) :
    Except String (List Path × List Path) := do
  let mut yes := []
  let mut no := []
  for path in paths do
    let (cond,b) :: tail := path.tests | throw "missing branch comparison"
    unless cond == guard do throw "inconsistent branch comparison"
    let rest := {path with tests := tail}
    if b then yes := rest :: yes else no := rest :: no
  return (yes.reverse,no.reverse)

private def walk (s : Space) : Nat → List Path → Except String (List String)
  | 0, _ => throw "scalar branch depth limit"
  | fuel+1, paths => do
    let path :: _ := paths | throw "missing scalar path"
    let steps := ["scalar_steps same"]
    let (versions,next) ← s.state "xs" path
    let (cond,_) :: _ := path.tests | do
      unless paths.length == 1 do throw "ambiguous scalar successor"
      return steps ++ ["scalar_ready \"successor\"",
        "refine ⟨" ++ next ++ ", ?_, ?_, ?_, rfl⟩",
        "· discovery_pure", "· cpp_discover_rank",
        "· first | rfl | (simp (disch := omega) only [Int.ofNat_sub]; rfl)"]
    let (yes,no) ← splitPaths paths cond
    let test ← s.expression versions true cond
    let mut cuts := []
    if s.observed then
      if let some (idx,below) := access cond then
        let j ← s.expression versions false idx
        let sign := if below then "" else "¬ "
        cuts := ["have inside : " ++ j ++ " < xs.length := by omega",
          "have aligned : " ++ j ++ " < observation xs key ↔ " ++ sign ++ test ++ " := by",
          "  unfold observation",
          "  discovery_cut_align (show xs = xs by rfl) (by assumption) inside"]
    return steps ++ ["scalar_ready \"branch\""] ++ cuts ++ ["apply Scalar.Run.branch " ++ test,
      "case guard => scalar_steps same", "case positive =>", "  intro"] ++
      indent (← walk s fuel yes) ++ ["case negative =>","  intro"] ++
      indent (← walk s fuel no)

def scalarProof (s : Space) : Except String String := do
  let p := s.plan
  let (_,start) ← s.state "xs" ⟨[],p.locals,[]⟩
  let binding := if p.scalarIds.length ≤ 1 then "rfl"
    else "Scalar.Pack.params selected roles binding c.base xs.length key"
  let script := [
    "apply Scalar.implementChecked selected (by rfl) (by decide)",
    "intro c key dom room", "generalize same : c.xs = xs at dom room ⊢", "unfold allowed at dom"] ++
    (if s.observed then ["have limited : observation xs key ≤ xs.length := by discovery_cut_bound observation"] else []) ++ [
    "have arity : (layout c.base xs.length key).length = " ++ toString p.params.length ++ " := rfl",
    "refine ⟨" ++ binding ++ ", of_decide_eq_true rfl, of_decide_eq_true rfl, ?_⟩",
    "scalar_steps same", "scalar_ready \"loop\"",
    "apply Scalar.Run.discover (inferred xs key) " ++ start,
    "all_goals try rfl",
    "all_goals simp only [inferred, outside, writes, result]",
    "· mut_unpack", "  discovery_pure",
    "· intro s valid", "  mut_unpack", "  scalar_steps same",
    "· intro s valid active", "  mut_unpack"] ++ indent (← walk s 128 p.paths) ++
    ["· intro s valid stopped", "  mut_unpack", "  scalar_steps same"] ++
    (if s.observed then ["  all_goals try unfold observation at *"] else []) ++
    ["  all_goals try unfold answer", "  all_goals discovery_pure"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in",
    "set_option maxHeartbeats 6000000 in", "theorem correct : spec := by"] ++ indent script)

end Theseus.Framework.Buffer.Discovery.Space
