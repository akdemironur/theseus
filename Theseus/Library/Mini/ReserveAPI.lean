import Theseus.Library.Mini.GrowAPI

/-! The public copy reserve method checks a signed request before
entering the growth path. Enclosing methods also reuse the exceptional
postcondition for length errors and failed in-capacity appends. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def rejected (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (cost : Nat) (code : Int) : Ensures :=
  fun e out w =>
  let j := m.blocks.size+cost
  iprop(⌜e = .raised (Catch.object j) ∧ w = [] ∧ Grow.RolledBack m out q.plan (cost+1) j code ∧
      v.live s q out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s q b ∗ Catch.rights γ j code)

namespace Reserve

def unchanged (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) : Ensures :=
  fun e out w =>
  iprop(⌜e = .value .unit ∧ w = [] ∧ out = Method.padded m 2 ∧
      v.live s q out ∧ pv.live q.plan out⌝ ∗ usingPlan v pv γ s q b)

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (n : Int) : Ensures :=
  if n > limit then rejected v pv γ m s q b 2 73
  else if n > q.cap then Grow.post v pv γ m s q b n.toNat none 2
  else unchanged v pv γ m s q b

def Spec (p : Program) (v : View) (pv : PlanView) : Prop :=
  ∀ {γ m s q b} {n : Int} {k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    m.blocks[0]? = some none → Fits n → Object.Ordinary k →
    (∀ j, escapesCleanup (Catch.object j) k = false) → m.blocks.size+9*q.size+26 ≤ 2^31 →
    Invocation γ p reserveName [.ptr s.loc,.num n] m (usingPlan v pv γ s q b)
      k vs (post v pv γ m s q b n)

end Reserve
end Theseus.Library.Mini
