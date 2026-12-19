import Theseus.Logic.IndexedMethod

/-! Invocation rules can describe changes to allocation lifetimes as
well as to the contents of a fixed footprint. An operand that changes
the store requires evaluating the receiver on both sides of the change. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

def Invocation (γ : GName) (p : Program) (name : String) (args : Stack)
    (m : Memory) (P : Assertion) (k : Code) (vs : Stack) (Q : Ensures) : Prop :=
  ∀ i order stack, gather order stack = (args,vs) →
    Rule γ p (.live (.invoke i name order :: k) stack m) m P k vs Q

variable {γ : GName} {p : Program} {name : String} {a : Addr}
  {m out : Memory} {P R : Assertion} {k : Code} {vs : Stack} {Q : Ensures}
  {i : Info} {self arg : Expr} {v : Value}

theorem Invocation.nullary (invoke : Invocation γ p name [.ptr a] m P k vs Q)
    (receiver : Eval p self m (.ptr a) m) :
    Rule γ p (.live (.eval (.call i name [self]) :: k) vs m) m P k vs Q := by
  intro hist post frame next
  apply To.wp Arguments.call1
  apply To.wp (receiver _ _)
  exact invoke i [0] (.ptr a :: vs) rfl hist post frame next

theorem Invocation.unary (invoke : Invocation γ p name [.ptr a,v] m P k vs Q)
    (receiver : Eval p self m (.ptr a) m) (other : Eval p arg m v m) :
    Rule γ p (.live (.eval (.call i name [self,arg]) :: k) vs m) m P k vs Q := by
  intro hist post frame next
  apply wp_call2 receiver other
  intro order stack hd
  exact invoke i order stack hd hist post frame next

/-- Both orders reach the same invocation even though the argument
may allocate, initialize or release storage. The result of computing
the receiver must agree in both stores. -/
theorem Invocation.unary_change (invoke : Invocation γ p name [.ptr a,v] out P k vs Q)
    (first : Eval p self m (.ptr a) m) (last : Eval p self out (.ptr a) out)
    (other : Eval p arg m v out)
    (transfer : heap γ m ∗ R ⊢ |==> (heap γ out ∗ P)) :
    Rule γ p (.live (.eval (.call i name [self,arg]) :: k) vs m) m R k vs Q := by
  intro hist post frame next
  have enter : ∀ order stack, gather order stack = ([.ptr a,v],vs) →
      iprop(heap γ m ∗ R ∗ frame ⊢ wp p (.live (.invoke i name order :: k) stack out) hist post) := by
    intro order stack hd
    refine BIBase.Entails.trans ?_ wp_update
    iintro ⟨H,X,F⟩
    imod transfer $$ [$H $X] with ⟨H,Y⟩
    imodintro
    iapply invoke i order stack hd hist post frame next $$ [$H $Y $F]
  exact Arguments.call2_after (C := fun s => iprop(heap γ m ∗ R ∗ frame ⊢ wp p s hist post))
    (fun _ _ => To.wp) wp_call_orders first other last enter

end Theseus.Logic.Indexed
