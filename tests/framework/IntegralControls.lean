import Theseus.Library.Integral.Increment
import Theseus.Library.Integral.Adjustment
import Theseus.Framework.IntegralMode
import Theseus.Framework.Method

namespace checks
open Theseus Theseus.Logic Theseus.Framework Theseus.Library.Integral Theseus.Framework.Integral

/--
error: unsolved goals
case rest.store.«examples/library/conversion.hpp:5:12».range
p : Program
link : Header.Linked increment p
x : Int
valid : Fits x
⊢ Fits (x + 1)

case rest.result.«examples/library/conversion.hpp:5:12».range
p : Program
link : Header.Linked increment p
x : Int
valid : Fits x
⊢ Fits (x + 1)
-/
#guard_msgs in
example {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x) :
    Write p "next_code" x (x+1) (x+1) := by
  cpp_verify using link

example {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x)
    (room : x < 2147483647) : Write p "next_code" x (x+1) (x+1) := by
  cpp_enter using link
  cpp_step
  cpp_resume

def adjustmentSite := cpp_select% (select adjustment_declarations (.method "Offset" "adjust"))
def difference := cpp_select% (field adjustment_declarations "Offset" "difference")

example {p : Program} (link : Header.Linked adjustment p)
    (c : Projection) (a : Addr) (g : Nat) {x n : Int} (valid : Fits (n-x)) :
    Output (adjustmentSite.link link) (difference.link link) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) := by
  fail_if_success
    have : Output (adjustmentSite.link link) (difference.link link) c a g x n (n-x)
        (if n-x = -1 then 1 else 0) := by cpp_verify
  cpp_verify

example : convert .uint (-1) = .num 4294967295 := Width.conversion .u32 (-1)
example : convert .int 2147483648 = .num (-2147483648) := Width.conversion .i32 2147483648
example : arithmetic .int 2147483648 = .error (.ub "signed integer overflow") :=
  Width.overflow .i32 (by unfold Width.Safe Fits; omega)
example : arithmetic .ulong (2^64) = .ok (.num 0) :=
  Width.arithmetic_ok .u64 (by trivial)

end checks
