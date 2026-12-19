import Theseus.Library.Mini.MoveModel
import Theseus.Library.Mini.RemoveAPI
import Theseus.Library.Mini.Automatic

/-! A vector move preserves the identities in the donor sequence. For
two distinct live objects assignment assumes a common plan and disjoint
owned blocks. Self assignment has its own single-resource rule. -/
noncomputable section
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def pair (v : View) (γ : GName) (s : Site) (q : State) (t : Site) (r : State) : Assertion :=
  iprop(v.own γ s q ∗ v.own γ t r)

def owners (v : View) (pv : PlanView) (γ : GName) (s : Site) (q : State)
    (t : Site) (r : State) (b : Budget) : Assertion :=
  iprop(pair v γ s q t r ∗ pv.own γ q.plan b)

def assigned (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site) (q : State)
    (t : Site) (r : State) (b : Budget) : Ensures := fun e out w =>
  iprop(⌜e = .value (.loc s.loc) ∧ w = releases q.items ∧
      Reclaim m out (2*q.size+2) (writes s t q) q.dynamic ∧ Expired m out q.dynamic ∧
      (∀ j, r.dynamic j → out.blocks[j]? = m.blocks[j]?) ∧
      v.live s r out ∧ v.live t (State.empty r.plan) out ∧ pv.live r.plan out ∧
      (∀ j, r.owns s j → ¬(State.empty r.plan).owns t j)⌝ ∗
    owners v pv γ s r t (State.empty r.plan) (counted b q.items))

def unchanged (v : View) (γ : GName) (m : Memory) (s : Site) (q : State) : Ensures :=
  fun e out w => iprop(⌜e = .value (.loc s.loc) ∧ w = [] ∧ out = Method.padded m 1 ∧
    v.live s q out⌝ ∗ v.own γ s q)

def stmt (f : Fresh) (i : Info) (arg : Expr) :=
  Stmt.seq [.decl f.binding (.construct i moveName [arg])]

structure Moved (f : Fresh) (t : Site) (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = f.bs.size + 6
  retired : out.blocks[f.bs.size+5]? = some none
  other : ∀ j : Nat, j < f.bs.size → ¬t.owns j → out.blocks[j]? = f.bs[j]?

def moved (v : View) (γ : GName) (f : Fresh) (t : Site) (r : State) : Ensures :=
  fun e out w => iprop(⌜e = .fall ∧ w = [] ∧ Moved f t out ∧ v.live f.site r out ∧
    v.live t (State.empty r.plan) out ∧ (∀ j, r.owns f.site j → ¬(State.empty r.plan).owns t j)⌝ ∗
      pair v γ f.site r t (State.empty r.plan))

structure Assignment (p : Program) (v : View) (pv : PlanView) : Prop where
  assign : ∀ {γ m s t q r b k vs}, v.live s q m → v.live t r m → pv.live q.plan m →
    Budget.Legal b → r.plan = q.plan → (∀ j, q.owns s j → ¬r.owns t j) →
    Object.Ordinary k → m.blocks.size + 2*q.size + 2 ≤ 2^31 →
    Invocation γ p assignName [.ptr s.loc,.loc t.loc] m (owners v pv γ s q t r b)
      k vs (assigned v pv γ m s q t r b)
  self : ∀ {γ m s q k vs}, v.live s q m → Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p assignName [.ptr s.loc,.loc s.loc] m (v.own γ s q) k vs (unchanged v γ m s q)

def Constructor (p : Program) (v : View) : Prop :=
  ∀ {γ f t r i arg k vs}, (i : Info).ty = ty → v.live t r (Fresh.before f) →
    Eval p arg f.destination (.loc t.loc) f.destination → f.bs.size + 6 ≤ 2^31 →
    Rule γ p (.live (.exec (stmt f i arg) :: k) vs f.before) f.before (v.own γ t r)
      k vs (moved v γ f t r)

end Theseus.Library.Mini.Transfer
