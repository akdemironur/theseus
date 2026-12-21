import Theseus.Framework.MutableInfer
import FrameProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Frame
cpp_mutable program "_Z5stampiPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies (fun _ limit j => (j : Int) < limit)
  ensures (fun _ limit a v => v = .unit ∧ Each a (fun j x => (j : Int) < limit → x = j))
  invariant (fun xs limit a i =>
    i ≤ xs.length ∧ Each a (fun j x => j < i → (j : Int) < limit → x = j))
  decreases (fun xs _ _ i => xs.length - i)
#print axioms correct
end Demo.Frame
