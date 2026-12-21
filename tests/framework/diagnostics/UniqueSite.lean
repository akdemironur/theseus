import tests.framework.diagnostics.Site
import tests.framework.invoke.Unique

namespace Theseus.Tests.Diagnostics.UniqueSite
open Framework Logic Logic.Indexed Library Library.Unique Applications.Owner Iris Iris.BI
local bi (IProp CppGF)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def root := cpp_select% (definition library releaseName)
def site := DiagnosticSite.atExpr root [0,1,0]
def binding : DiagnosticSite.Bound root ``root [0,1,0] 5 site :=
  DiagnosticSite.bind root ``root [0,1,0] 5 rfl rfl

theorem applyRule : ∀ {p : Program}, Header.Linked library p →
    ∀ γ (m : Memory) s h k vs (P : Assertion), Object.Ordinary k → representation.valid m s h →
    m.blocks.size + 2 ≤ 2^31 → (P ⊢ representation.own γ s h) →
    Invocation γ p releaseName [.ptr s.loc] m P k vs (released representation γ m s h) :=
  by
    intro p link γ m s h k vs P ordinary live room own i order stack gather
    have call := InvokeCases.Unique.body link γ m s h k vs ordinary live room i order stack gather
    exact call.consequence own (fun _ _ _ => by iintro H; iframe)

#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ γ (m : Memory) s h k vs (P : Assertion), Object.Ordinary k → representation.valid m s h →
    m.blocks.size + 2 ≤ 2^31 → (P ⊢ representation.own γ s h) →
    Invocation γ p releaseName [.ptr s.loc] m P k vs (released representation γ m s h)

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ γ (m : Memory) s h k vs (P : Assertion), Object.Ordinary k → representation.valid m s h →
    m.blocks.size + 2 ≤ 2^31 →
    Invocation γ p releaseName [.ptr s.loc] m P k vs (released representation γ m s h)
end

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ γ (m : Memory) s h k vs (P : Assertion), Object.Ordinary k → representation.valid m s h →
    m.blocks.size + 2 ≤ 2^31 → (P ⊢ representation.own γ s h) →
    Invocation γ p releaseName [.ptr s.loc] m P k vs (released representation γ m s h)
theorem repaired : ∀ {p : Program}, Header.Linked library p →
    ∀ γ (m : Memory) s h k vs (P : Assertion), Object.Ordinary k → representation.valid m s h →
    m.blocks.size + 2 ≤ 2^31 → (P ⊢ representation.own γ s h) →
    Invocation γ p releaseName [.ptr s.loc] m P k vs (released representation γ m s h) := by cpp_apply_vc
end

#print axioms applyRule
#print axioms repaired

end Theseus.Tests.Diagnostics.UniqueSite
