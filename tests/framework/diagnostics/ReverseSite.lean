import tests.framework.diagnostics.Site
import Theseus.Library.IntList.ReverseStep

/-! Redirect node->next after head has moved past the node. The remaining
    list is ready, but the detached node still needs its own slot evidence. -/
namespace Theseus.Tests.Diagnostics.ReverseSite
open Framework Logic Logic.Indexed Library.IntList

def root := cpp_select% (definition library "_ZN7IntList7reverseEv")
def site := DiagnosticSite.atExpr root [0,1,1,2,0]
def binding : DiagnosticSite.Bound root ``root [0,1,1,2,0] 5 site :=
  DiagnosticSite.bind root ``root [0,1,1,2,0] 5 rfl rfl

theorem selected :
    Source.revSteps[2]? = some (.eval site) := rfl

def target (m : Memory) (s : Site) (xs ys : List Node) (holes : Nat) (n : Node) : Prop :=
  Stable.Exec library (.eval site) (iteration m s ys holes n)
    (iteration (put m n.next (n.link (.ptr (top xs))) (.ptr (top ys))) s ys holes n)

section
#cpp_probe_vc site : ∀ (m : Memory) (s : Site) (xs ys : List Node) (holes : Nat) (n : Node),
  Ready m s xs → NodeAt m n (top xs) → target m s xs ys holes n
end

section
attribute [local cpp_vc_rule] redirect
#cpp_probe_vc site : ∀ (m : Memory) (s : Site) (xs ys : List Node) (holes : Nat) (n : Node),
  Ready m s xs → target m s xs ys holes n
end

section
attribute [local cpp_vc_rule] redirect
#cpp_probe_vc site : ∀ (m : Memory) (s : Site) (xs ys : List Node) (holes : Nat) (n : Node),
  Ready m s xs → NodeAt m n (top xs) → target m s xs ys holes n

theorem repaired (m : Memory) (s : Site) (xs ys : List Node) (holes : Nat) (n : Node)
    (rest : Ready m s xs) (node : NodeAt m n (top xs)) :
    target m s xs ys holes n := by cpp_apply_vc
end

#print axioms repaired
end Theseus.Tests.Diagnostics.ReverseSite
