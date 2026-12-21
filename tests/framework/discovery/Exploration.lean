import Theseus.Framework.Discover
import Development

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Examples.Gap
cpp_discover program "_Z9close_gapPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num 0)
#print axioms correct
end Examples.Gap

namespace Examples.Classify
cpp_discover program "_Z8classifyPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num xs.length)
#print axioms correct
end Examples.Classify

namespace Examples.Back
cpp_discover program "_Z14mark_backwardsPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i))
#print axioms correct
end Examples.Back

namespace Examples.Reload
cpp_discover program "_Z9countdownPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num 0)
#print axioms correct
end Examples.Reload

namespace Examples.Overshoot
cpp_discover program "_Z6stridePii"
  requires (fun xs _ => xs.length ≤ 2147483645)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ ∃ i : Nat, v = .num i ∧ xs.length ≤ i ∧ i ≤ xs.length + 2)
#print axioms correct
end Examples.Overshoot

namespace Examples.Weight
cpp_discover program "_Z5weighPii"
  requires (fun xs _ => xs.length ≤ 1073741823)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ ∃ t : Nat, v = .num t ∧ xs.length ≤ t ∧ t ≤ 2 * xs.length)
#print axioms correct
end Examples.Weight
