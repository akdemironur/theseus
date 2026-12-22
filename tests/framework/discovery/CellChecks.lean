import Theseus.Framework.DiscoverConcrete
import Theseus.Framework.DiscoverInspect
import Development

/-! The observations concern the slice after the call. The final
    machine integer is the content of the selected cell. -/
namespace CellExamples
open Theseus Framework Framework.Buffer Mutable Concrete

set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

cpp_inspect_discovery First from Examples.program "_Z14mark_backwardsPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies (fun _ _ j => j = 0)
  ensures (fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i))
  on "exit" from 0 take 1
cpp_refute_cell frame from First.selected input [0,7] key 0 at 1 within 256
#print axioms frame

cpp_inspect_discovery Shift from Examples.program "_Z14mark_backwardsPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i + 1))
  on "exit" from 0 take 1
cpp_refute_cell shifted from Shift.selected input [3] key 0 at 0 within 192
#print axioms shifted

cpp_inspect_discovery Reverse from Examples.program "_Z8classifyPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => v = .num xs.length ∧ a = xs.reverse)
  on "exit" from 0 take 1
cpp_refute_cell negative from Reverse.selected input [-2,5] key 0 at 0 within 256
#print axioms negative

example : DisprovesAt First.selected First.allowed First.writes First.result [0,7] 0 1 1 := frame
example : DisprovesAt Shift.selected Shift.allowed Shift.writes Shift.result [3] 0 0 0 := shifted
example : DisprovesAt Reverse.selected Reverse.allowed Reverse.writes Reverse.result [-2,5] 0 0 (-2) :=
  negative

end CellExamples
