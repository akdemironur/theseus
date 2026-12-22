import Theseus.Framework.DiscoverConcrete
import InspectChecks

/-! Read the same imported program as input inspection. The proof of an
    implication failure is neither a premise nor an execution witness. -/
namespace CallExamples
open Theseus Framework Framework.Buffer Mutable Concrete InspectChecks

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

cpp_refute_call overshoot from Exact.selected input [0] key 0 within 96
#print axioms overshoot

cpp_inspect_discovery Double from Examples.program "_Z5weighPii"
  requires (fun xs _ => xs.length ≤ 1073741823)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num (2 * xs.length))
  on "exit" from 0 take 1
cpp_refute_call mixed from Double.selected input [-2,0] key 0 within 256
#print axioms mixed

cpp_inspect_discovery More from Examples.program "_Z8classifyPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num (xs.length + 1))
  on "exit" from 0 take 1
cpp_refute_call short from More.selected input [] key 3 within 128
cpp_refute_call another from More.selected input [5,0] key (-2) within 256
#print axioms short
#print axioms another

/-- Four independent endpoint expectations, including an unused argument,
    two signed data branches, zero length and a negative comparison key. -/
example : Disproves Exact.selected Exact.allowed Exact.writes Exact.result [0] 0 3 := overshoot
example : Disproves Double.selected Double.allowed Double.writes Double.result [-2,0] 0 3 := mixed
example : Disproves More.selected More.allowed More.writes More.result [] 3 0 := short
example : Disproves More.selected More.allowed More.writes More.result [5,0] (-2) 2 := another

end CallExamples
