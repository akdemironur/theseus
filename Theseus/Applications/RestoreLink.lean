import Theseus.Applications.RestoreAttempt
import Theseus.Applications.RestoreLifecycle
import Theseus.Framework.Reference

namespace Theseus.Applications.Restoration
open Logic Framework

theorem increment (n : Int) (fits : Fits n) (room : n < 2147483647) :
    Write restore "bump" n (n+1) (n+1) := by
  cpp_verify

theorem bump : BumpSpec restore :=
  fun γ i k vs m a g n fits room => (increment n fits room).spec γ i k vs m a g

theorem attempt_verified : Guard.AttemptSpec :=
  openAttempt (constructor_spec constructor_body) (destructor_spec destructor_body) bump

end Theseus.Applications.Restoration
