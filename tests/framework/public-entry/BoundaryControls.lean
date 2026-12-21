import AwardOpen
import StackOpen

namespace Boundary
open Theseus Logic Framework Framework.Finite

private def length : Stmt → Nat
  | .block ss => ss.length
  | _ => 0

theorem crossed {p : Program} (award : PublicEntry p AwardCase.body) :
    ¬ PublicEntry p StackCase.body := by
  intro stack
  have h := award.unique stack
  exact (by decide +kernel : length AwardCase.body ≠ length StackCase.body) (congrArg length h)

open scoped Theseus.Framework.PublicEntry in
example {p q : Program} (_entry : PublicEntry q AwardCase.body)
    (_award : Library.Tutorial.Spec p) (_table : Interface BitStack.api p) : True := by
  fail_if_success
    have : VerifiedMain p (· = 42) (fun _ => False) := by cpp_client
  fail_if_success
    have : VerifiedMain p (· = 20120111) (fun _ => False) := by cpp_client finite using _table
  fail_if_success
    have := AwardCase.caller _entry _award
  trivial

end Boundary
