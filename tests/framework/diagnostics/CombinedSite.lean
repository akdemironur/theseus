import tests.framework.diagnostics.Site
import CombinedBindings

/-! At the actual transfer branch, the destination is an existing empty
    owner. Its support cannot be recovered from the source permission. -/
noncomputable section
namespace Theseus.Tests.Diagnostics.CombinedSite
open Framework Library Logic Logic.Indexed Combined Combined.Native Owner.Client Iris Iris.BI
local bi (IProp CppGF)

def root := cpp_select% (definition Pair.clientAB "main")
def site := DiagnosticSite.atExpr root [2,2,0,0]
def binding : DiagnosticSite.Bound root ``root [2,2,0,0] 19 site :=
  DiagnosticSite.bind root ``root [2,2,0,0] 19 rfl rfl

theorem selected (base : Memory) :
    site = move.send ab.b (src base).id (dst base).id := rfl

section
attribute [local cpp_vc_rule] Owner.Client.send
attribute [-cpp_vc_rule] Owner.Client.send
#cpp_probe_vc site : ∀ (W : Owner.View) (γ : GName) (base m : Memory) (k : Code) (vs : Stack),
  Ops Pair.clientAB ab.b W → Owner.moves (Combined.held base) none = move.yes →
  (src base).root ≠ (dst base).root → localAt m (src base) → localAt m (dst base) →
  W.supports m (src base) (some (base.blocks.size+1)) → W.supports m (dst base) none →
  m.blocks[0]? = some none → Object.Ordinary k → m.blocks.size+1 ≤ 2^31 →
  Rule γ Pair.clientAB (.live (.exec (move.stmt ab.b (src base).id (dst base).id) :: k) vs m)
    m iprop(W.own γ (src base) (Combined.held base) ∗ W.own γ (dst base) none) k vs
    (sent W γ m (src base) (dst base) (Combined.held base) none)
end

section
attribute [local cpp_vc_rule] Owner.Client.send
#cpp_probe_vc site : ∀ (W : Owner.View) (γ : GName) (base m : Memory) (k : Code) (vs : Stack),
  Ops Pair.clientAB ab.b W → Owner.moves (Combined.held base) none = move.yes →
  (src base).root ≠ (dst base).root → localAt m (src base) → localAt m (dst base) →
  W.supports m (src base) (some (base.blocks.size+1)) →
  m.blocks[0]? = some none → Object.Ordinary k → m.blocks.size+1 ≤ 2^31 →
  Rule γ Pair.clientAB (.live (.exec (move.stmt ab.b (src base).id (dst base).id) :: k) vs m)
    m iprop(W.own γ (src base) (Combined.held base) ∗ W.own γ (dst base) none) k vs
    (sent W γ m (src base) (dst base) (Combined.held base) none)
end

section
attribute [local cpp_vc_rule] Owner.Client.send
#cpp_probe_vc site : ∀ (W : Owner.View) (γ : GName) (base m : Memory) (k : Code) (vs : Stack),
  Ops Pair.clientAB ab.b W → Owner.moves (Combined.held base) none = move.yes →
  (src base).root ≠ (dst base).root → localAt m (src base) → localAt m (dst base) →
  W.supports m (src base) (some (base.blocks.size+1)) → W.supports m (dst base) none →
  m.blocks[0]? = some none → Object.Ordinary k → m.blocks.size+1 ≤ 2^31 →
  Rule γ Pair.clientAB (.live (.exec (move.stmt ab.b (src base).id (dst base).id) :: k) vs m)
    m iprop(W.own γ (src base) (Combined.held base) ∗ W.own γ (dst base) none) k vs
    (sent W γ m (src base) (dst base) (Combined.held base) none)

theorem repaired : ∀ (W : Owner.View) (γ : GName) (base m : Memory) (k : Code) (vs : Stack),
    Ops Pair.clientAB ab.b W → Owner.moves (Combined.held base) none = move.yes →
    (src base).root ≠ (dst base).root → localAt m (src base) → localAt m (dst base) →
    W.supports m (src base) (some (base.blocks.size+1)) → W.supports m (dst base) none →
    m.blocks[0]? = some none → Object.Ordinary k → m.blocks.size+1 ≤ 2^31 →
    Rule γ Pair.clientAB (.live (.exec (move.stmt ab.b (src base).id (dst base).id) :: k) vs m)
      m iprop(W.own γ (src base) (Combined.held base) ∗ W.own γ (dst base) none) k vs
      (sent W γ m (src base) (dst base) (Combined.held base) none) := by cpp_apply_vc
#print axioms repaired
end

end Theseus.Tests.Diagnostics.CombinedSite
