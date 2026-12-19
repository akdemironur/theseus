import Theseus.Library.Mini.GrowInput

/-! A public copy-growth specification. Charge limits determine which
exit a caller receives. A negative counter disables its check. The
offset counts slots bound by an enclosing method before growth. -/
noncomputable section
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Enough (b : Budget) (n : Nat) :=
  (b.allocations < 0 ∨ (n : Int) ≤ b.allocations) ∧
  (b.copies < 0 ∨ (n : Int) ≤ b.copies)

structure Refusal where
  partialState : State
  paid : Budget
  final : Budget
  cost : Nat
  code : Int

def Refusal.site (r : Refusal) (m : Memory) (offset : Nat) :=
  (m.blocks.size+offset)+13+7*r.partialState.size+r.cost

def Refusal.budget (r : Refusal) := counted r.final r.partialState.items

def refusedTable (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (offset : Nat) : Ensures := fun e out w =>
  let j := m.blocks.size+offset+11
  iprop(⌜e = .raised (Catch.object j) ∧ w = [] ∧ RolledBack m out q.plan (offset+12) j 71 ∧
      v.live s q out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s q b ∗ Catch.rights γ j 71)

def refusedCopy (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (last : Option Item) (offset : Nat) : Ensures := fun e out w =>
  iprop(∃ r : Refusal,
    ⌜e = .raised (Catch.object (r.site m offset)) ∧
      w = events (Method.padded m offset) r.partialState.items ∧ w.Nodup ∧
      r.partialState.size < count q last ∧ r.partialState.contents = q.contents.take r.partialState.size ∧
      Copy.Passed (b.spend .allocation) r.partialState.size r.paid ∧
      Copy.Refused r.paid r.cost r.code r.final ∧
      RolledBack m out q.plan (offset+(16+9*r.partialState.size+r.cost)) (r.site m offset) r.code ∧
      (∀ j, r.partialState.owns ⟨"d19",m.blocks.size+offset+3⟩ j → out.blocks[j]? = some none) ∧
      v.live s q out ∧ pv.live q.plan out⌝ ∗
    usingPlan v pv γ s q r.budget ∗ Catch.rights γ (r.site m offset) r.code)

def completed (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (n : Nat) (last : Option Item) (offset : Nat) : Ensures := fun e out w =>
  iprop(∃ u : State, ∃ paid : Budget,
    ⌜e = .value .unit ∧ w = completedEvents (Method.padded m offset) q.items ∧ w.Nodup ∧
      Copy.Passed (b.spend .allocation) u.size paid ∧ u.size = count q last ∧
      u.contents = desired q last ∧ u.cap = n ∧
      Completed m out s q u (offset+(17+7*u.size+2*q.size)) ∧ v.live s u out ∧ pv.live u.plan out⌝ ∗
    usingPlan v pv γ s u (counted paid q.items))

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (n : Nat) (last : Option Item) (offset : Nat) : Ensures :=
  if b.allocations = 0 then refusedTable v pv γ m s q b offset
  else if Enough (b.spend .allocation) (count q last) then completed v pv γ m s q b n last offset
  else refusedCopy v pv γ m s q b last offset

def Spec (p : Program) (v : View) (pv : PlanView) (borrow : Append.SourceView) : Prop :=
  ∀ {γ m s q b n last k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    m.blocks[0]? = some none → Input borrow m s q last → 0 < n → n ≤ limit → count q last ≤ n →
    Object.Ordinary k → (∀ j, escapesCleanup (Catch.object j) k = false) →
    m.blocks.size+9*q.size+24 ≤ 2^31 →
    Invocation γ p growName [.ptr s.loc,.num n,.ptr (arg last)] m (usingPlan v pv γ s q b)
      k vs (post v pv γ m s q b n last 0)

end Theseus.Library.Mini.Grow
