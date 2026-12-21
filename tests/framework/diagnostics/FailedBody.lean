import tests.framework.diagnostics.Site
import Theseus.Library.Recovery.Body
import Theseus.Logic.GuardLocal

/-! Enter propagation for throw 7 after both field initializations.
    Crossing a cleanup barrier cannot be silently assumed here. -/
namespace Theseus.Tests.Diagnostics.FailedBody
open Framework Logic Library.Recovery

def root := cpp_select% (definition body "_ZN10NestedPairC1ERi")
def site := DiagnosticSite.atExpr root [2,0,0]
def binding : DiagnosticSite.Bound root ``root [2,0,0] 4 site :=
  DiagnosticSite.bind root ``root [2,0,0] 4 rfl rfl
def operand := DiagnosticSite.atExpr root [2,0,0,0]
theorem selected : site = .raise site.info (some operand) ∧
    operand = .lit operand.info 7 ∧ operand.info.ty = .int := ⟨rfl,rfl,rfl⟩

def target (m out : Memory) (v : Value) (k : Code) (vs : Stack) : Prop :=
  To body (.live (.eval site :: .drop :: k) vs m)
    (.live (.propagate ⟨.int,v⟩ :: .drop :: k) vs out)

section
attribute [local cpp_vc_rule] To.raiseInt
#cpp_probe_vc site : ∀ (m out : Memory) (v : Value) (k : Code) (vs : Stack),
  Eval body operand m (.num 7) m → operand.info.ty = .int → m.inConstant = false →
  m.newException .int (.num 7) = .ok (out,v) → target m out v k vs
end

section
#cpp_probe_vc site : ∀ (m out : Memory) (v : Value) (k : Code) (vs : Stack),
  Eval body operand m (.num 7) m → operand.info.ty = .int → m.inConstant = false →
  m.newException .int (.num 7) = .ok (out,v) →
  escapesCleanup ⟨.int,v⟩ (.drop :: k) = false → target m out v k vs
end

section
attribute [local cpp_vc_rule] To.raiseInt
#cpp_probe_vc site : ∀ (m out : Memory) (v : Value) (k : Code) (vs : Stack),
  Eval body operand m (.num 7) m → operand.info.ty = .int → m.inConstant = false →
  m.newException .int (.num 7) = .ok (out,v) →
  escapesCleanup ⟨.int,v⟩ (.drop :: k) = false → target m out v k vs

theorem repaired (m out : Memory) (v : Value) (k : Code) (vs : Stack)
    (arg : Eval body operand m (.num 7) m) (ty : operand.info.ty = .int)
    (runtime : m.inConstant = false) (alloc : m.newException .int (.num 7) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ (.drop :: k) = false) :
    target m out v k vs := by cpp_apply_vc
end

#print axioms repaired
end Theseus.Tests.Diagnostics.FailedBody
