import Theseus.Framework.ScalarInfer
import Distinct

open Theseus Framework Framework.Buffer.Scalar Logic

namespace Demo.Auto.Different
cpp_readonly Distinct.program "_Z14different_fromiiPKi"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.countP (fun x => decide (x ≠ k)))
#print axioms correct
end Demo.Auto.Different
