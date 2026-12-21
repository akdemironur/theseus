import StampSpec
import StampMain

namespace Stamp
open Theseus Logic

/-- Any program with this entry and this contract. No provider proof is in scope. -/
theorem consume {p : Program} (entry : initial p = initial original) (api : API p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  cpp_client

end Stamp
