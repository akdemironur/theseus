import Header
import Theseus.Framework.BranchVC

namespace Check
open Theseus Theseus.Logic

theorem whole {p : Program} (link : Header.Linked src p) (x : Int) (fit : Fits x) :
    cpp_ref p "adjust" [x ↦ if x < 1 then x+1 else x] returns (if x < 1 then x+1 else x) := by
  cpp_enter using link
  cpp_vc_run

theorem replay {p : Program} (link : Header.Linked src p) (x : Int) (fit : Fits x) :
    cpp_ref p "adjust" [x ↦ if x < 1 then x+1 else x] returns (if x < 1 then x+1 else x) := by
  cpp_enter using link
  cpp_vc_step
  cpp_replay "miss" => cpp_vc_run
  cpp_vc_step
  cpp_vc_step
  cpp_vc_step
  cpp_report
  cpp_replay "miss" => cpp_vc_run
  cpp_vc_step
  cpp_vc_step
  cpp_report "nested.step"
  fail_if_success (cpp_replay "nested.step" => cpp_vc_run); done
  cpp_replay "nested.step" => cpp_vc_run
  cpp_vc_run

end Check
