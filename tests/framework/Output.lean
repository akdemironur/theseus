import Stamp
import Offset
import Theseus.Framework.Method

/-! Recheck these same proofs on both the original and shifted headers.
The object and the output may be in arbitrary live storage. -/
namespace checks
open Theseus Theseus.Framework Theseus.Logic

def stampType := "stationery::Stamp"
def applyOutput := cpp_select% (select stamp_declarations (.method stampType "apply")
  "int (int &) const noexcept")
def stampDelta := cpp_select% (field stamp_declarations stampType "delta")

theorem addDelta {p : Program} (link : Header.Linked stamp p) (c : Projection)
    (a : Addr) (g : Nat) (x n : Int) (bound : Fits (n+x)) :
    Output (applyOutput.link link) (stampDelta.link link) c a g x n (n+x) (n+x) := by
  cpp_verify

def adjust := cpp_select% (select offset_declarations (.method "Offset" "adjust"))
def base := cpp_select% (field offset_declarations "Offset" "base")

theorem difference {p : Program} (link : Header.Linked offset p) (c : Projection)
    (a : Addr) (g : Nat) (x n : Int) (bound : Fits ((x-n)*2)) :
    Output (adjust.link link) (base.link link) c a g x n (x-n) ((x-n)*2) := by
  cpp_verify

example {p : Program} (link : Header.Linked offset p) (c : Projection)
    (a : Addr) (g : Nat) (x n : Int) (bound : Fits ((x-n)*2)) :
    Output (adjust.link link) (base.link link) c a g x n (x-n) ((x-n)*2) := by
  fail_if_success have : Output (adjust.link link) (base.link link) c a g x n (n-x) ((x-n)*2) := by cpp_verify
  cpp_enter
  cpp_step
  · guard_target = Fits (x-n)
    cpp_range
  cpp_resume

end checks
