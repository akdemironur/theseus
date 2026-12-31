import Theseus.Framework.RegionDiscover
import FrameProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Infer.Frame
cpp_discover_regions Demo.Frame.program "_Z5stampiPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies (fun _ limit j => (j : Int) < limit)
  ensures (fun _ limit a v => v = .unit ∧ Each a (fun j x => (j : Int) < limit → x = j))
#print axioms correct
end Demo.Infer.Frame
