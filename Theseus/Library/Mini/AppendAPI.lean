import Theseus.Library.Mini.RemoveAPI
import Theseus.Library.Added
import Theseus.Library.Catch

/-! The private in-capacity operation can read an existing vector
element or an independently borrowed source with the same plan.
The postcondition exposes exact credits, allocation cost and either
a new identity or the old state together with the exception rights. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {q : State}
theorem State.Borrow.push {i : Nat} {y : Item} (view : q.Borrow i y) (x : Item) :
    (q.push x).Borrow i y := by
  unfold Borrow State.push
  rw [List.getElem?_append_left view.within]
  exact view

namespace Append

def nextBudget (b : Budget) := (b.spend .allocation).spend .copy
def nextItem (m : Memory) (src : Item) : Item := ⟨m.blocks.size+2,src.value⟩

abbrev SourceView := Memory → Plan → Item → Prop

def Input (borrow : SourceView) (m : Memory) (s : Site) (q : State) (src : Item) :=
  (∃ i, q.Borrow i src) ∨
    (borrow m q.plan src ∧ Fits src.value ∧ ∀ j, src.owns j → ¬q.touches s j)

def fault (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (cost : Nat) (code : Int) : Ensures :=
  fun e out w =>
  iprop(⌜e = .raised (Catch.object (m.blocks.size+cost)) ∧ w = [] ∧
    (∃ mid, Changes m mid cost q.plan.owns ∧ out = Dynamic.install mid (Dynamic.Rollback.errorBlock code)) ∧
    v.live s q out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s q b ∗ Catch.rights γ (m.blocks.size+cost) code)

def appended (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (src : Item) (b : Budget) : Ensures :=
  fun e out w =>
  let x := nextItem m src
  iprop(⌜e = .value .unit ∧ w = [] ∧ Added m out 7 (q.touches s) x.owns ∧
    v.live s (q.push x) out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s (q.push x) (nextBudget b))

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (src : Item) (b : Budget) : Ensures :=
  if b.allocations = 0 then fault v pv γ m s q b 2 71
  else if b.copies = 0 then fault v pv γ m s q (b.spend .allocation) 7 72
  else appended v pv γ m s q src b

def Spec (p : Program) (v : View) (pv : PlanView) (borrow : SourceView) : Prop :=
  ∀ {γ m s q b src k vs}, v.live s q m → pv.live q.plan m → Input borrow m s q src →
    q.size < q.cap → Budget.Legal b → Object.Ordinary k → m.blocks.size + 8 ≤ 2^31 →
    (∀ j, escapesCleanup (Catch.object j) k = false) →
    Invocation γ p appendName [.ptr s.loc,.loc src.loc] m (usingPlan v pv γ s q b) k vs
      (post v pv γ m s q src b)

theorem Spec.call {p : Program} {v : View} {pv : PlanView} {borrow : SourceView}
    {γ : GName} {m : Memory} {s : Site} {b : Budget} {src : Item} {k : Code} {vs : Stack}
    {i : Info} {self arg : Expr} (spec : Spec p v pv borrow)
    (live : v.live s q m) (plan : pv.live q.plan m) (input : Input borrow m s q src)
    (space : q.size < q.cap) (budget : b.Legal) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 8 ≤ 2^31) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (receiver : Eval p self m (.ptr s.loc) m) (source : Eval p arg m (.loc src.loc) m) :
    Rule γ p (.live (.eval (.call i appendName [self,arg]) :: k) vs m) m
      (usingPlan v pv γ s q b) k vs (post v pv γ m s q src b) :=
  (spec live plan input space budget ordinary room safe).unary receiver source

end Append
end Theseus.Library.Mini
