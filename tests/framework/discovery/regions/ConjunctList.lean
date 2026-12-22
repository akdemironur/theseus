import Theseus.Framework.Discover
import Program

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Mixed.Nonempty
cpp_discover Demo.program "_Z11count_equalPKiii"
  requires (fun xs _ => xs ≠ [] ∧ xs.length ≤ 2147483647)
  modifies (fun _ _ _ => False)
  ensures (fun xs k a v => a = xs ∧ a ≠ [] ∧ v = .num (xs.count k))
#print axioms correct
end Mixed.Nonempty
