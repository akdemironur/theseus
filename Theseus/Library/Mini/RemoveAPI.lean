import Theseus.Library.Mini.Contract
import Theseus.Library.Mini.PlanContract
import Theseus.Library.Mini.Removal
import Theseus.Logic.Invocation

/-! Public shrinking methods. The postcondition gives the exact reverse
destructor word, the identities that expired, the new budget and exclusive
permissions for the retained state. The caller can frame other objects. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Expired (m out : Memory) (E : Nat → Prop) :=
  ∀ j, ((∃ block, m.blocks[j]? = some (some block)) ∧ out.blocks[j]? = some none) ↔ E j

def usingPlan (v : View) (pv : PlanView) (γ : GName) (s : Site) (q : State) (b : Budget) :=
  iprop(v.own γ s q ∗ pv.own γ q.plan b)

def removed (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q next : State) (b : Budget) (xs : List Item) (cost : Nat) : Ensures :=
  fun e out w =>
    iprop(⌜e = .value .unit ∧ w = releases xs ∧ w.Nodup ∧
      Reclaim m out cost (q.touches s) (inside xs) ∧ Expired m out (inside xs) ∧
      v.live s next out ∧ pv.live next.plan out⌝ ∗
        usingPlan v pv γ s next (counted b xs))

def Remove (p : Program) (v : View) (pv : PlanView) (fn : String) (q next : State)
    (xs : List Item) (cost : Nat) : Prop :=
  ∀ {γ m s b k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    Invocation γ p fn [.ptr s.loc] m (usingPlan v pv γ s q b) k vs
      (removed v pv γ m s q next b xs cost)

structure Removals (p : Program) (v : View) (pv : PlanView) : Prop where
  pop : ∀ {q x}, Remove p v pv popName (q.push x) q [x] 2
  clear : ∀ {q}, Remove p v pv clearName q q.cleared q.items (2*q.size+1)

theorem Remove.apply {p : Program} {v : View} {pv : PlanView} {fn : String}
    {q next : State} {xs : List Item} {cost : Nat} {γ : GName} {m : Memory}
    {s : Site} {b : Budget} {k : Code} {vs : Stack} {i : Info} {self : Expr}
    (spec : Remove p v pv fn q next xs cost)
    (live : v.live s q m) (plan : pv.live q.plan m) (legal : b.Legal)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + cost ≤ 2^31)
    (receiver : Eval p self m (.ptr s.loc) m) :
    Rule γ p (.live (.eval (.call i fn [self]) :: k) vs m) m
      (usingPlan v pv γ s q b) k vs (removed v pv γ m s q next b xs cost) :=
  (spec live plan legal ordinary room).nullary receiver

theorem Remove.use {p : Program} {v : View} {pv : PlanView} {fn : String}
    {q next : State} {xs : List Item} {cost : Nat} {γ : GName} {m : Memory}
    {s : Site} {b : Budget} {k : Code} {vs : Stack} {i : Info} {self : Expr}
    {R : Assertion} {w : Word} {Φ : Post}
    (spec : Remove p v pv fn q next xs cost)
    (live : v.live s q m) (plan : pv.live q.plan m) (legal : b.Legal)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + cost ≤ 2^31)
    (receiver : Eval p self m (.ptr s.loc) m)
    (continueWith : ∀ out, v.live s next out → pv.live next.plan out →
      Reclaim m out cost (q.touches s) (inside xs) → Expired m out (inside xs) →
      (releases xs).Nodup →
      heap γ out ∗ usingPlan v pv γ s next (counted b xs) ∗ R ⊢
        wp p (.live k (.unit :: vs) out) (w ++ releases xs) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.eval (.call i fn [self]) :: k) vs m) w Φ := by
  refine spec.apply live plan legal ordinary room receiver w Φ R ?_
  intro e out word
  unfold removed
  iintro ⟨H,⟨%facts,V⟩,F⟩
  obtain ⟨rfl,rfl,unique,step,exactly,valid,budget⟩ := facts
  simp only [resume]
  iapply continueWith out valid budget step exactly unique $$ [$H $V $F]

end Theseus.Library.Mini
