import Theseus.Framework.Discover
import Program

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace IndependentCut
cpp_discover Demo.program "_Z11lower_boundPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  modifies (fun _ _ _ => False)
  ensures (fun xs k a v => a = xs ∧ v = .num (xs.findIdx (fun x => decide (k ≤ x))))
#print axioms correct
end IndependentCut
