import Theseus.Library.Mini.ReserveAPI

/-! The push input may be a borrow from the receiving vector or a
separate live object sharing its plan. The successful non-growing
path preserves prior borrows, while copy growth changes every identity. -/
noncomputable section
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def next (q : State) := grow q.size

def newItem (m : Memory) (src : Item) : Item := ⟨m.blocks.size+3,src.value⟩

def appended (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (src : Item) (b : Budget) : Ensures :=
  fun e out w =>
  let x := newItem m src
  iprop(⌜e = .value .unit ∧ w = [] ∧ Added m out 8 (q.touches s) x.owns ∧
    v.live s (q.push x) out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s (q.push x) (Append.nextBudget b))

def inCapacity (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (src : Item) (b : Budget) : Ensures :=
  if b.allocations = 0 then rejected v pv γ m s q b 3 71
  else if b.copies = 0 then rejected v pv γ m s q (b.spend .allocation) 8 72
  else appended v pv γ m s q src b

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (src : Item) (b : Budget) : Ensures :=
  if q.size < q.cap then inCapacity v pv γ m s q src b
  else if q.size = limit then rejected v pv γ m s q b 1 73
  else Grow.post v pv γ m s q b (next q) (some src) 2

def Spec (p : Program) (v : View) (pv : PlanView) (borrow : Append.SourceView) : Prop :=
  ∀ {γ m s q b src k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    m.blocks[0]? = some none → Append.Input borrow m s q src → Object.Ordinary k →
    (∀ j, escapesCleanup (Catch.object j) k = false) → m.blocks.size+9*q.size+26 ≤ 2^31 →
    Invocation γ p pushName [.ptr s.loc,.loc src.loc] m (usingPlan v pv γ s q b)
      k vs (post v pv γ m s q src b)

/-- A separately live source can also refer to a different live plan.
The header rejects that mismatch before either capacity check. -/
def Mismatch (p : Program) (v : View) (pv : PlanView) (borrow : Append.SourceView) : Prop :=
  ∀ {γ m s q b src r k vs}, v.live s q m → pv.live q.plan m → pv.live r m → borrow m r src →
    r.root ≠ q.plan.root → Object.Ordinary k →
    (∀ j, escapesCleanup (Catch.object j) k = false) → m.blocks.size+2 ≤ 2^31 →
    Invocation γ p pushName [.ptr s.loc,.loc src.loc] m (usingPlan v pv γ s q b)
      k vs (rejected v pv γ m s q b 1 74)

end Theseus.Library.Mini.Push
