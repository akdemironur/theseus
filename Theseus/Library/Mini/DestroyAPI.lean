import Theseus.Library.Mini.RemoveAPI

/-! A vector can be destroyed with an arbitrary continuation, including
an exception continuation. The shared plan is returned. Every previously
present block lost by the operation belongs to the old vector footprint. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Site.entry (s : Site) : RollbackTrace.Event := .entered ⟨s.loc,0,dtorName⟩

theorem Site.entries_once (s : Site) {xs : List Item} (ok : separated xs) :
    (s.entry :: releases xs).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,releases_once ok⟩
  intro found
  obtain ⟨_,_,eq⟩ := List.mem_map.mp found
  have bad : trackedDtorName = dtorName :=
    congrArg RollbackTrace.Ticket.dtor (RollbackTrace.Event.entered.inj eq)
  exact (by decide : trackedDtorName ≠ dtorName) bad

def destroyed (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) : Ensures := fun e out w =>
  iprop(⌜e = .fall ∧ w = s.entry :: releases q.items ∧ w.Nodup ∧
    Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧ Expired m out (q.owns s) ∧
    pv.live q.plan out⌝ ∗ pv.own γ q.plan (counted b q.items))

def Destructor (p : Program) (v : View) (pv : PlanView) : Prop :=
  ∀ {γ m s q b k vs}, v.live s q m → pv.live q.plan m → Budget.Legal b →
    m.blocks.size + 2*q.size + 2 ≤ 2^31 →
    Rule γ p (.live (.destroy dtorName (.loc s.loc) :: k) vs m) m (usingPlan v pv γ s q b)
      k vs (destroyed pv γ m s q b)

theorem Destructor.use {p : Program} {v : View} {pv : PlanView} {γ : GName}
    {m : Memory} {s : Site} {q : State} {b : Budget} {k : Code} {vs : Stack}
    {R : Assertion} {w : Word} {Φ : Post}
    (spec : Destructor p v pv) (live : v.live s q m) (plan : pv.live q.plan m)
    (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31)
    (continueWith : ∀ out, pv.live q.plan out →
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) → Expired m out (q.owns s) →
      (s.entry :: releases q.items).Nodup →
      heap γ out ∗ pv.own γ q.plan (counted b q.items) ∗ R ⊢
        wp p (.live k vs out) (w ++ (s.entry :: releases q.items)) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.destroy dtorName (.loc s.loc) :: k) vs m) w Φ := by
  refine spec live plan legal room w Φ R ?_
  intro e out word
  unfold destroyed
  iintro ⟨H,⟨%facts,B⟩,F⟩
  obtain ⟨rfl,rfl,unique,step,exactly,valid⟩ := facts
  simp only [resume]
  iapply continueWith out valid step exactly unique $$ [$H $B $F]

def PlanDestructor (p : Program) (pv : PlanView) : Prop :=
  ∀ {γ m r b k vs}, pv.live r m →
    Rule γ p (.live (.destroy "" (.loc r.loc) :: k) vs m) m (pv.own γ r b) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [] ∧ Reclaim m out 0 r.owns r.owns ∧
        Expired m out r.owns⌝))

theorem PlanDestructor.use {p : Program} {pv : PlanView} {γ : GName}
    {m : Memory} {r : Plan} {b : Budget} {k : Code} {vs : Stack}
    {R : Assertion} {w : Word} {Φ : Post}
    (spec : PlanDestructor p pv) (live : pv.live r m)
    (continueWith : ∀ out, Reclaim m out 0 r.owns r.owns → Expired m out r.owns →
      heap γ out ∗ R ⊢ wp p (.live k vs out) w Φ) :
    heap γ m ∗ pv.own γ r b ∗ R ⊢ wp p (.live (.destroy "" (.loc r.loc) :: k) vs m) w Φ := by
  refine spec live w Φ R ?_
  intro e out word
  iintro ⟨H,%facts,F⟩
  obtain ⟨rfl,rfl,step,exactly⟩ := facts
  simp only [resume,List.append_nil]
  iapply continueWith out step exactly $$ [$H $F]

end Theseus.Library.Mini
