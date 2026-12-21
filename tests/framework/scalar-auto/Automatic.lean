import Theseus.Framework.ScalarInfer
import Program

open Theseus Framework Framework.Buffer.Scalar Logic

namespace Demo.Auto.Count
cpp_readonly program "_Z11count_equalPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.count k)
#print axioms correct
end Demo.Auto.Count

namespace Demo.Auto.Lower
cpp_readonly program "_Z11lower_boundPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k ≤ x)))
#print axioms correct
end Demo.Auto.Lower
