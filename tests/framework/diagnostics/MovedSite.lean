import tests.framework.diagnostics.Site
import Theseus.Framework.Invoke
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Library
import Moved

namespace Theseus.Tests.Diagnostics.MovedSite
open Framework Logic Library.Tutorial

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def root := cpp_select% (definition shifted "_Z5awardRi")
def site := DiagnosticSite.atExpr root [1,0]
def binding : DiagnosticSite.Bound root ``root [1,0] 0 site :=
  DiagnosticSite.bind root ``root [1,0] 0 rfl rfl

theorem applyRule : ∀ {p : Program}, Header.Linked shifted p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2) :=
  by
    intro p link
    cpp_invoke_body root using link with none

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked shifted p →
    ∀ n : Int, Fits n → RefSpec p "award" n (n+3) ((n+3)*2)
end

#cpp_probe_vc site : ∀ {p : Program}, Header.Linked shifted p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2)

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked shifted p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2)
theorem repaired : ∀ {p : Program}, Header.Linked shifted p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2) := by cpp_apply_vc
end

#print axioms applyRule
#print axioms repaired
theorem moved :
    let old := cpp_select% (definition library "_Z5awardRi")
    old.signature = root.signature ∧ old.key = root.key ∧
    (DiagnosticSite.atExpr old [1,0]).info.atLoc = "examples/library/award.hpp:5:10" ∧
    site.info.atLoc = "tests/framework/diagnostics/moved.hpp:7:10" := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms moved

end Theseus.Tests.Diagnostics.MovedSite
