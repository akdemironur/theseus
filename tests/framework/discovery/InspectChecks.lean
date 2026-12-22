import Theseus.Framework.DiscoverInspect
import Development

/-! Work directly from the imported functions, without a proof module. -/
namespace InspectChecks
open Theseus Framework Framework.Buffer Mutable Discovery

set_option maxHeartbeats 6000000

-- The body advances by three. Exact length is too strong.
cpp_inspect_discovery Exact from Examples.program "_Z6stridePii"
  requires (fun xs _ => xs.length ≤ 2147483645)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num xs.length)
  on "exit" from 0 take 2

cpp_explain_discovery wrongEnd from Exact.selected on "exit" 0 within 50

/-- The vector at length one with cursor three also refutes the same
    exit implication. This check is independent of vector enumeration. -/
theorem three :
    Explain.Refuted Exact.selected wrongEnd.query [1,0,3] :=
  Explain.checked (by decide)

-- The actual lower and upper bounds leave no failed exit implication.
cpp_inspect_discovery Range from Examples.program "_Z6stridePii"
  requires (fun xs _ => xs.length ≤ 2147483645)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ ∃ i : Nat, v = .num i ∧ xs.length ≤ i ∧ i ≤ xs.length + 2)
  on "exit" from 0 take 1

example : Exact.selected = Range.selected := rfl

/-- Evaluate the projected initializer, enabled edge and terminal return
    at length one. This covers the affine model alone. -/
private def projectedStep : Option Int := do
  let plan ← (Flow.discover Exact.selected.fn).toOption
  let s := (Space.ofPlan plan).classify
  let [e] ← s.edges.toOption | none
  let start ← (s.images plan.locals).mapM fun f => f.map (Failure.eval [1,0,0])
  guard (e.guards.all fun f => decide (Failure.eval start f ≤ 0))
  let next ← e.next.mapM fun f => f.map (Failure.eval start)
  guard (next == [1,0,3])
  guard ((s.regions plan.guard false).any fun region =>
    region.all fun f => decide (Failure.eval next f ≤ 0))
  return Failure.eval next (← s.affine (← plan.ret))

theorem contrast : projectedStep = some 3 ∧ Exact.allowed [0] 0 ∧
    ¬ Exact.result [0] 0 [0] (.num 3) ∧ Range.result [0] 0 [0] (.num 3) := by
  refine ⟨?_,?_,?_,rfl,3,rfl,?_,?_⟩
  · decide
  · unfold Exact.allowed
    decide
  · simp [Exact.result]
  · decide
  · decide

/-- error: no such exit implication among 0 -/
#guard_msgs in
cpp_explain_discovery stale from Range.selected on "exit" 0 within 50

-- The second path adds one to the total.
cpp_inspect_discovery Weight from Examples.program "_Z5weighPii"
  requires (fun xs _ => xs.length ≤ 1073741823)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ ∃ t : Nat, v = .num t ∧ xs.length ≤ t ∧ t ≤ 2 * xs.length)
  on "step" from 12 take 1

cpp_explain_discovery secondEdge from Weight.selected on "step" 12 within 2

#print axioms wrongEnd
#print axioms three
#print axioms contrast
#print axioms secondEdge

end InspectChecks
