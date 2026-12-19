import Theseus.Library.Mini.ReserveAPI

/-! The capacity and failure plan select the exit before any destructive
transfer. The copy counter is irrelevant. Only allocations of the table
and zero-valued placeholders can exhaust the plan. -/
noncomputable section
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def tempSite (m : Memory) : Site := ⟨"d30",m.blocks.size+2⟩

def pay (b : Budget) (n : Nat) : Budget :=
  if b.allocations < 0 then b else {b with allocations := b.allocations - n}

abbrev Enough (b : Budget) (n : Nat) := b.allocations < 0 ∨ (n : Int) < b.allocations

def failed (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) : Ensures := fun e out w =>
  let i := b.allocations.toNat-1
  let j := m.blocks.size+12+6*i
  iprop(∃ u : State,
    ⌜e = .raised (Catch.object j) ∧ w = (tempSite m).entry :: releases u.items ∧ w.Nodup ∧
      u.size = i ∧ i < q.size ∧ u.contents = List.replicate i 0 ∧
      Grow.RolledBack m out q.plan (15+8*i) j 71 ∧
      (∀ l, u.owns (tempSite m) l → out.blocks[l]? = some none) ∧
      v.live s q out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s q (counted (pay b (i+1)) u.items) ∗ Catch.rights γ j 71)

def completed (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (n : Nat) : Ensures := fun e out w =>
  iprop(∃ u : State,
    ⌜e = .value .unit ∧ w = releases q.items ++ [(tempSite m).entry] ∧ w.Nodup ∧
      u.size = q.size ∧ u.contents = q.contents ∧ u.cap = n ∧
      Grow.Completed m out s q u (16+9*q.size) ∧ v.live s u out ∧ pv.live u.plan out⌝ ∗
    usingPlan v pv γ s u (counted (pay b (q.size+1)) q.items))

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (n : Int) : Ensures :=
  if n > limit then rejected v pv γ m s q b 2 73
  else if n ≤ q.cap then Reserve.unchanged v pv γ m s q b
  else if b.allocations = 0 then rejected v pv γ m s q b 10 71
  else if Enough b q.size then completed v pv γ m s q b n.toNat
  else failed v pv γ m s q b

def Spec (p : Program) (v : View) (pv : PlanView) : Prop :=
  ∀ {γ m s q b} {n : Int} {k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    m.blocks[0]? = some none → Fits n → Object.Ordinary k →
    (∀ j, escapesCleanup (Catch.object j) k = false) → m.blocks.size+9*q.size+26 ≤ 2^31 →
    Invocation γ p reserveMoveName [.ptr s.loc,.num n] m (usingPlan v pv γ s q b)
      k vs (post v pv γ m s q b n)

end Theseus.Library.Mini.Relocate
