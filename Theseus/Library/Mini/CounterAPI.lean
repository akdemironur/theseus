import Theseus.Library.Mini.PlanContract

/-! Direct access to the public counters of a GrowthPlan. The caller
can set either controlled failure index and read the destruction count.
These operations borrow the existing budget without duplicating it. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Charge.id : Charge → String
  | .allocation => "d0"
  | .copy => "d1"

def Charge.assign (c : Charge) (e rhs : Expr) (i : Info) :=
  Stmt.eval (.binary i "=" (.member i e c.id) rhs)

def destructionCount (e : Expr) (i j : Info) :=
  Expr.cast i "LValueToRValue" (.member j e "d2")

structure Counters (p : Program) (pv : PlanView) : Prop where
  assign : ∀ {γ m r b e rhs i n k vs} (c : Charge), pv.live r m →
    Eval p e m (.loc r.loc) m → Eval p rhs m (.num n) m → Fits n →
    Rule γ p (.live (.exec (c.assign e rhs i) :: k) vs m) m (pv.own γ r b) k vs
      (fun exit out w => iprop(⌜exit = .fall ∧ w = [] ∧ Changes m out 0 r.owns ∧ pv.live r out⌝ ∗
        pv.own γ r (b.replace c n)))
  read : ∀ {γ m r b e i j}, pv.live r m → Eval p e m (.loc r.loc) m →
    heap γ m ∗ pv.own γ r b ⊢ ⌜Eval p (destructionCount e i j) m (.num b.destroyed) m⌝

end Theseus.Library.Mini
