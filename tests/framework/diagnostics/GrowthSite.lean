import tests.framework.diagnostics.Site
import Theseus.Applications.Growth.Iteration
import Theseus.Library.Mini.Program

/-! The cursor increment after a completed copy needs a live integer
    slot in the current store. The lookup and bound alone leave it open. -/
namespace Theseus.Tests.Diagnostics.GrowthSite
open Framework Library Library.Mini Logic Logic.Indexed Applications.Rebuild

def root := cpp_select% (definition program "_ZN10MiniVector13copy_and_growEiPK7Tracked")
def site := DiagnosticSite.atExpr root [0,2,1,1,0]
def binding : DiagnosticSite.Bound root ``root [0,2,1,1,0] 10 site :=
  DiagnosticSite.bind root ``root [0,2,1,1,0] 10 rfl rfl

section
attribute [local cpp_vc_rule] Scan.increment
#cpp_probe_vc site : ∀ (m : Memory) (u : Mini.State) (j : Nat),
  m.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩) → u.size < limit →
  Exec program (.eval site) m (Scan.next m j u.size)
end

section
attribute [local cpp_vc_rule] Scan.increment
attribute [-cpp_vc_rule] Scan.increment
#cpp_probe_vc site : ∀ (m : Memory) (u : Mini.State) (j : Nat),
  Slot m ⟨j,0⟩ (Scan.index u.size) 0 .int .live (.num u.size) →
  m.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩) → u.size < limit →
  Exec program (.eval site) m (Scan.next m j u.size)
end

section
attribute [local cpp_vc_rule] Scan.increment
#cpp_probe_vc site : ∀ (m : Memory) (u : Mini.State) (j : Nat),
  Slot m ⟨j,0⟩ (Scan.index u.size) 0 .int .live (.num u.size) →
  m.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩) → u.size < limit →
  Exec program (.eval site) m (Scan.next m j u.size)

theorem repaired : ∀ (m : Memory) (u : Mini.State) (j : Nat),
    Slot m ⟨j,0⟩ (Scan.index u.size) 0 .int .live (.num u.size) →
    m.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩) → u.size < limit →
    Exec program (.eval site) m (Scan.next m j u.size) := by cpp_apply_vc
#print axioms repaired
end

end Theseus.Tests.Diagnostics.GrowthSite
