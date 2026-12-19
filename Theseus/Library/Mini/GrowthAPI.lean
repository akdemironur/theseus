import Theseus.Library.Mini.Growth
import Theseus.Library.Mini.RemoveAPI

/-! A checked temporary declaration as used inside both growth methods.
If allocation fails, the first local in the enclosing block fails before
registration. The caller gets the live exception and its previous plan. -/
noncomputable section
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def successPost (g : Growth) (v : View) (pv : PlanView) (γ : GName) (b : Budget) :
    Ensures := fun e out w =>
  iprop(⌜e = .fall ∧ w = [] ∧ g.Created out ∧ v.live g.f.site g.state out ∧ pv.live g.r out⌝ ∗
    usingPlan v pv γ g.f.site g.state (b.spend .allocation))

def failurePost (g : Growth) (pv : PlanView) (γ : GName) (b : Budget) :
    Ensures := fun e out w =>
  iprop(⌜e = .raised g.ex ∧ w = [] ∧ out = g.exception ∧ pv.live g.r out ∧
    (∀ j, j < g.f.bs.size → out.blocks[j]? = g.f.bs[j]?) ∧
    (∀ j, g.f.bs.size ≤ j → j < g.table → out.blocks[j]? = some none)⌝ ∗
    pv.own γ g.r b ∗ Catch.rights γ g.table 71)

structure Constructor (p : Program) (v : View) (pv : PlanView) : Prop where
  normal : ∀ {γ g b k vs i ref bound}, pv.live (Growth.r g) g.f.before →
    g.f.bs.size+9 ≤ 2^31 → (i : Info).ty = ty →
    Eval p ref g.f.destination (.loc g.r.loc) g.f.destination →
    Eval p bound g.f.destination (.num g.cap) g.f.destination →
    Object.Ordinary k → Budget.Legal b → b.allocations ≠ 0 → 0 < g.cap → g.cap ≤ limit →
    Rule γ p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before) g.f.before
      (pv.own γ g.r b) k vs (g.successPost v pv γ b)
  refused : ∀ {γ g b k vs i ref bound rest}, pv.live (Growth.r g) g.f.before →
    g.f.bs.size+9 ≤ 2^31 → (i : Info).ty = ty →
    Eval p ref g.f.destination (.loc g.r.loc) g.f.destination →
    Eval p bound g.f.destination (.num g.cap) g.f.destination →
    Object.Ordinary k → Budget.allocations b = 0 → escapesCleanup g.ex k = false →
    g.f.sc = {} → nextUnwind g.ex k = .cleanup [.leave] rest →
    Rule γ p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before) g.f.before
      (pv.own γ g.r b) rest vs (g.failurePost pv γ b)

end Theseus.Library.Mini.Growth
