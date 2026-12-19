import Theseus.Library.Mini.TrackedAPI
import Theseus.Library.Catch

/-! Client view of dynamic tracked construction. The new-expression is
evaluated in a fresh block of the caller. On a failed copy the exception
continues through that block's exit, as determined by nextUnwind. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def fresh (m : Memory) (z : Int) : Item := ⟨m.blocks.size,z⟩

structure Created (m out : Memory) (q : Plan) : Prop where
  scopes : out.scopes = m.enter.scopes
  extent : out.blocks.size = m.blocks.size + 5
  temps : ∀ j, m.blocks.size + 3 ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  keep : ∀ j, j < m.blocks.size → ¬q.owns j → out.blocks[j]? = m.blocks[j]?

def created (γ : GName) (v : View) (pv : PlanView) (m : Memory) (q : Plan)
    (z : Int) (b : Budget) : Ensures := fun exit out events =>
  let x := fresh m z
  iprop(⌜exit = .value (.ptr x.loc) ∧ events = [] ∧ v.live x out ∧ pv.live q out ∧ Created m out q⌝ ∗
    v.own γ q x ∗ pv.own γ q b)

def exception (m : Memory) := Catch.object (m.blocks.size+5)
def restored (m : Memory) :=
  Dynamic.install {m with blocks := Object.holes m.blocks 5} (Dynamic.Rollback.errorBlock 72)

def failure (γ : GName) (pv : PlanView) (m : Memory) (q : Plan) (b : Budget) :
    Ensures := fun exit out events =>
  iprop(⌜exit = .raised (exception m) ∧ events = [] ∧ out = restored m ∧ pv.live q out⌝ ∗
    pv.own γ q b ∗ Catch.rights γ (m.blocks.size+5) 72)

def make (s t : String) (fn : String) (args : List Expr) :=
  Expr.newObj ⟨ptrTy,.prvalue,s⟩ none
    (some (.construct ⟨trackedTy,.prvalue,t⟩ fn args))

structure Create (p : Program) (v : View) (pv : PlanView)
    (borrow : Memory → Plan → Item → Prop) : Prop where
  direct : ∀ {γ m q b z s t e arg}, pv.live q m → m.blocks.size + 5 ≤ 2^31 →
    Eval p e m.enter (.num z) m.enter → Eval p arg m.enter (.loc q.loc) m.enter →
    Expression γ p (make s t trackedCtorName [e,arg]) m.enter (pv.own γ q b)
      (created γ v pv m q z b)
  copy : ∀ {γ m q b src s t e k vs}, pv.live q m → borrow m q src → Budget.Legal b →
    b.copies ≠ 0 → m.blocks.size + 5 ≤ 2^31 → Eval p e m.enter (.loc src.loc) m.enter →
    Object.Ordinary k →
    Rule γ p (.live (.eval (make s t trackedCopyName [e]) :: k) vs m.enter) m.enter
      (pv.own γ q b) k vs (created γ v pv m q src.value (b.spend .copy))
  failed : ∀ {γ m q b src s t e k vs rest}, pv.live q m → borrow m q src →
    b.copies = 0 → m.blocks.size + 6 ≤ 2^31 → Eval p e m.enter (.loc src.loc) m.enter →
    Object.Ordinary k → escapesCleanup (exception m) k = false →
    nextUnwind (exception m) k = .cleanup [.leave] rest →
    Rule γ p (.live (.eval (make s t trackedCopyName [e]) :: k) vs m.enter) m.enter
      (pv.own γ q b) rest vs (failure γ pv m q b)

end Theseus.Library.Mini.Tracked
