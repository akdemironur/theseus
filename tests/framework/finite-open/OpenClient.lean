import OpenEntry
import OpenModel
import ParametricClient

namespace BitStack
open Theseus Logic Framework.Finite

def answer : Int := 20120111

set_option maxHeartbeats 25000000 in
open scoped Theseus.Framework.Finite.Parametric in
theorem caller {p : Program}
    (entry : initial p = .live [.exec entryBody, .endCall "main" .int] [] {})
    (publicAPI : Interface api p) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  cpp_client finite using publicAPI

end BitStack
