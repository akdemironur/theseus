import tests.framework.diagnostics.Site
import tests.framework.invoke.Award

namespace Theseus.Tests.Diagnostics.AwardSite
open Framework Logic Library.Tutorial

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def root := cpp_select% (definition library "_Z5awardRi")
def site := DiagnosticSite.atExpr root [1,0]
def binding : DiagnosticSite.Bound root ``root [1,0] 0 site :=
  DiagnosticSite.bind root ``root [1,0] 0 rfl rfl

theorem applyRule : ∀ {p : Program}, Header.Linked library p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2) :=
  fun link => InvokeCases.Award.body link

#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2)

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ n : Int, Fits n → RefSpec p "award" n (n+3) ((n+3)*2)
end

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2)
theorem repaired : ∀ {p : Program}, Header.Linked library p →
    ∀ n : Int, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2) := by cpp_apply_vc
end

#print axioms applyRule
#print axioms repaired

end Theseus.Tests.Diagnostics.AwardSite
