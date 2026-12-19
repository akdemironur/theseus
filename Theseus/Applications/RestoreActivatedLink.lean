import Theseus.Applications.RestoreActivated
import Theseus.Applications.RestoreLifecycle

namespace Theseus.Applications.Restoration
open Logic Framework

theorem activated : Guard.AttemptSpec := by
  apply openActivated (constructor_spec constructor_body) (destructor_spec destructor_body)
  intro γ i k vs m a g n fits room
  have written : Write restore "bump" n (n+1) (n+1) := by cpp_verify
  exact written.spec γ i k vs m a g

end Theseus.Applications.Restoration
