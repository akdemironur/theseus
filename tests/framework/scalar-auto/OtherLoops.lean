import Theseus.Framework.ScalarInfer
import Variants

open Theseus Framework Framework.Buffer.Scalar Logic

namespace Demo.Auto.Below
cpp_readonly Variants.program "_Z5belowiPKii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.countP (fun x => decide (x < k)))
#print axioms correct
end Demo.Auto.Below

namespace Demo.Auto.After
cpp_readonly Variants.program "_Z5afteriiPKi"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k < x)))
#print axioms correct
end Demo.Auto.After

namespace Demo.Auto.Length
cpp_readonly Variants.program "_Z11length_onlyPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs _ => xs.length)
#print axioms correct
end Demo.Auto.Length
