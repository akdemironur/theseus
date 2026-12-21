import Program
import JoinGate
import Theseus.Applications.OwnerRegistration

/-! Program is the checked public guarded_move.cpp import, staged as
    case.cpp using the same header and declaration options as the gate. -/
namespace GateJoin
open Theseus Library.Unique Framework Framework.Automatic Campaign

theorem direct {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_client

theorem client {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_automatic_start
  repeat' first | apply gate false | apply gate true | cpp_automatic_step

#print axioms client
end GateJoin
