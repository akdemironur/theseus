import tests.framework.diagnostics.Site
import tests.framework.invoke.Queue

namespace Theseus.Tests.Diagnostics.QueueSite
open Framework Logic Logic.Indexed Library Library.Queue

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def root := cpp_select% (definition library pushName)
def site := DiagnosticSite.atExpr root [0,1,0]
def binding : DiagnosticSite.Bound root ``root [0,1,0] 1 site :=
  DiagnosticSite.bind root ``root [0,1,0] 1 rfl rfl

theorem applyRule : ∀ {p : Program}, Header.Linked library p →
    ∀ (s : Site) g n (xs : List Int) x, Fits x →
    Indexed.Method p pushName (concrete.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR Certified :=
  fun link => InvokeCases.Queue.body link

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ (s : Site) g n (xs : List Int) x,
    Indexed.Method p pushName (concrete.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR Certified
end

#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ (s : Site) g n (xs : List Int) x, Fits x →
    Indexed.Method p pushName (concrete.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR Certified

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked library p →
    ∀ (s : Site) g n (xs : List Int) x, Fits x →
    Indexed.Method p pushName (concrete.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR Certified
theorem repaired : ∀ {p : Program}, Header.Linked library p →
    ∀ (s : Site) g n (xs : List Int) x, Fits x →
    Indexed.Method p pushName (concrete.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR Certified := by cpp_apply_vc
end

#print axioms applyRule
#print axioms repaired

end Theseus.Tests.Diagnostics.QueueSite
