import Theseus.Library.Mini.LocalSite
import Theseus.Library.Mini.AppendAPI

/-! Public rules for automatic GrowthPlan and Tracked declarations.
The permission for a source remains separate from the vector that
may borrow it. Only its destructor consumes that permission. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Active (m : Memory) (j : Nat) := ∃ b, m.blocks[j]? = some (some b) ∧ b.phase = .live

structure LocalView where
  live : Memory → Plan → Item → String → Prop
  own : GName → Plan → Item → Assertion
  borrow : Append.SourceView
  source : ∀ {m r x id}, live m r x id → borrow m r x
  active : ∀ {m r x id}, live m r x id → Active m x.root
  extend : ∀ {m out r x id}, live m r x id →
    (∀ j, j < m.blocks.size → x.owns j → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live out r x id

def PlanDeclaration (p : Program) (pv : PlanView) : Prop :=
  ∀ {γ f i k vs}, (i : Info).ty = planTy → (f : Fresh).bs.size ≠ 0 →
    f.before.constantFloor = none → f.bs.size + 5 ≤ 2^31 →
    Rule γ p (.live (.exec (LocalPlan.stmt f i) :: k) vs f.before) f.before iprop(emp) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [] ∧ LocalEffect f out f.planScope ∧ pv.live f.plan out⌝ ∗
        pv.own γ f.plan Budget.initial))

def LocalDeclaration (p : Program) (lv : LocalView) (pv : PlanView) : Prop :=
  ∀ {γ f r b i j l n k vs}, (i : Info).ty = trackedTy → (j : Info).ty = .int → Fits n →
    pv.live r (f : Fresh).before → f.before.lookup r.id = .ok (.loc r.loc) → r.id ≠ f.id →
    f.bs.size + 5 ≤ 2^31 →
    Rule γ p (.live (.exec (LocalTracked.stmt f i j l r n) :: k) vs f.before) f.before
      (pv.own γ r b) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [] ∧ LocalEffect f out f.trackedScope ∧
        pv.live r out ∧ lv.live out r (f.item n) f.id⌝ ∗ pv.own γ r b ∗ lv.own γ r (f.item n)))

def LocalDestructor (p : Program) (lv : LocalView) (pv : PlanView) : Prop :=
  ∀ {γ m r b x id k vs}, lv.live m r x id → pv.live r m →
    (∀ j, x.owns j → ¬r.owns j) → Budget.Legal b → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m) m
      iprop(pv.own γ r b ∗ lv.own γ r x) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [.entered ⟨x.loc,0,trackedDtorName⟩] ∧
        pv.live r out ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
        out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
        (∀ j, j < m.blocks.size → ¬x.owns j → ¬r.owns j → out.blocks[j]? = m.blocks[j]?)⌝ ∗
        pv.own γ r b.record))

structure Locals (p : Program) (v : View) (lv : LocalView) (pv : PlanView) : Prop where
  plan : PlanDeclaration p pv
  source : LocalDeclaration p lv pv
  destroy : LocalDestructor p lv pv
  planActive : ∀ {m r}, pv.live r m → Active m r.root
  vectorActive : ∀ {m s q}, v.live s q m → Active m s.root

end Theseus.Library.Mini
