import Theseus.Applications.RecoverActivated
import Theseus.Applications.RecoverLifecycle

namespace Theseus.Applications.Restoration.Header
open Logic Framework

theorem implementation (body : Stmt) : AttemptAt (unit body) := by
  apply operation body (build body) (release body)
  intro γ i k vs m a g n fits room
  have written : Write (unit body) "bump" n (n+1) (n+1) := by cpp_verify
  exact written.spec γ i k vs m a g

theorem provide (p : Program) (linked : p = unit (mainOf p)) : AttemptAt p :=
  linked.symm ▸ implementation (mainOf p)

end Theseus.Applications.Restoration.Header
