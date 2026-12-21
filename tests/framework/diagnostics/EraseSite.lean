import tests.framework.diagnostics.Site
import tests.framework.invoke.Erase

namespace Theseus.Tests.Diagnostics.EraseSite
open Framework Logic Logic.Indexed Buffer Iris Iris.BI InvokeCases
local bi (IProp CppGF)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def root := cpp_select% (definition erase "_Z9clear_allPii")
def site := DiagnosticSite.atExpr root [0,0]
def binding : DiagnosticSite.Bound root ``root [0,0] 0 site :=
  DiagnosticSite.bind root ``root [0,0] 0 rfl rfl

theorem applyRule : ∀ {p : Program}, Header.Linked (Invoke.beforeMain erase) p →
    ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → xs.length ≤ 2147483647 → m.blocks.size + 2 ≤ 2^31 →
    Expression γ p (.call i "_Z9clear_allPii" [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Buffer.Footprint m out a 2⌝ ∗
        slice γ a g (List.replicate xs.length 0))) :=
  fun link => Erase.body link

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked (Invoke.beforeMain erase) p →
    ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    xs.length ≤ 2147483647 → m.blocks.size + 2 ≤ 2^31 →
    Expression γ p (.call i "_Z9clear_allPii" [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Buffer.Footprint m out a 2⌝ ∗
        slice γ a g (List.replicate xs.length 0)))
end

#cpp_probe_vc site : ∀ {p : Program}, Header.Linked (Invoke.beforeMain erase) p →
    ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → xs.length ≤ 2147483647 → m.blocks.size + 2 ≤ 2^31 →
    Expression γ p (.call i "_Z9clear_allPii" [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Buffer.Footprint m out a 2⌝ ∗
        slice γ a g (List.replicate xs.length 0)))

section
attribute [local cpp_vc_rule] applyRule
#cpp_probe_vc site : ∀ {p : Program}, Header.Linked (Invoke.beforeMain erase) p →
    ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → xs.length ≤ 2147483647 → m.blocks.size + 2 ≤ 2^31 →
    Expression γ p (.call i "_Z9clear_allPii" [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Buffer.Footprint m out a 2⌝ ∗
        slice γ a g (List.replicate xs.length 0)))
theorem repaired : ∀ {p : Program}, Header.Linked (Invoke.beforeMain erase) p →
    ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → xs.length ≤ 2147483647 → m.blocks.size + 2 ≤ 2^31 →
    Expression γ p (.call i "_Z9clear_allPii" [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Buffer.Footprint m out a 2⌝ ∗
        slice γ a g (List.replicate xs.length 0))) := by cpp_apply_vc
end

#print axioms applyRule
#print axioms repaired

end Theseus.Tests.Diagnostics.EraseSite
