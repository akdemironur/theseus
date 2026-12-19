import Theseus.Library.Mini.HistoryRules
import Theseus.Library.Mini.MoveAPI
import Theseus.Library.Mini.Shared

/-! Execute a history with another fully independent allocation on
the same plan. This keeps the second vector available in the next
state even when the first vector changed the shared plan. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Pair (v : View) (pv : PlanView) (m : Memory) (s : Site) (q : State)
    (t : Site) (r : State) (b : Budget) : Prop where
  active : Ready v pv s m q b
  other : v.live t r m
  same : r.plan = q.plan
  apart : ∀ j, q.owns s j → ¬r.owns t j

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m out : Memory} {s t : Site} {q r u : State} {b c : Budget}
  {k : Code} {vs : Stack} {es : List Call} {ops : List Op} {rs : List Record}
  {w : Word} {Φ : Post} {R : Assertion}

theorem Pair.reverse (h : Pair v pv m s q t r b) : Pair v pv m t r s q b :=
  ⟨⟨h.other,h.same.symm ▸ h.active.plan,h.active.budget,h.active.zero⟩,h.active.vector,
    h.same.symm,fun j other own => h.apart j own other⟩

theorem Trace.growth (h : Trace s m q b ops out u c rs) : u.size ≤ q.size + ops.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons step _ _ _ ih => have := step.bound; rw [List.length_cons]; omega

theorem Pair.saved (h : Pair v pv m s q t r b) (share : Shared v pv)
    (trace : Trace s m q b ops out u c rs) :
    ∀ j, j < m.blocks.size → r.owns t j → out.blocks[j]? = m.blocks[j]? := by
  intro j lt other
  refine trace.cost.choose_spec.1.added.same j lt ?_
  rintro (own|plan)
  · exact h.apart j own other
  · exact share.disjoint h.other j other (h.same.symm ▸ plan)

theorem Pair.advance (h : Pair v pv m s q t r b)
    (spec : Spec p v pv borrow) (share : Shared v pv)
    (active : Ready v pv s out u c) (trace : Trace s m q b ops out u c rs) :
    Pair v pv out s u t r c := by
  have effect := trace.cost.choose_spec.1
  have same := h.same.trans effect.shared.symm
  refine ⟨active,share.restore h.other (same.symm ▸ active.plan) (h.saved share trace),same,?_⟩
  intro j own other
  have was := effect.previous (spec.bound h.other (.inl other)) (.inl own)
  exact h.apart j (was.resolve_right (fun plan =>
    share.disjoint h.other j other (h.same.symm ▸ plan))) other

theorem beside (spec : Spec p v pv borrow) (share : Shared v pv)
    (pair : Pair v pv m s q t r b)
    (legal : Admits p v pv borrow s m q b es ops) (ordinary : Object.Ordinary k)
    (free : Free m k) (room : m.blocks.size + slots q.size ops.length ≤ 2^31)
    (next : ∀ out u c rs, Pair v pv out s u t r c → Trace s m q b ops out u c rs →
      heap γ out ∗ Transfer.owners v pv γ s u t r c ∗ R ⊢
        wp p (.live k vs out) (w ++ events rs) Φ) :
    heap γ m ∗ Transfer.owners v pv γ s q t r b ∗ R ⊢ wp p (.live (code es k) vs m) w Φ := by
  unfold Transfer.owners Transfer.pair at next ⊢
  iintro ⟨H,⟨⟨S,T⟩,P⟩,F⟩
  have run := sequence (γ := γ) (vs := vs) spec pair.active legal ordinary free room
    w Φ iprop(v.own γ t r ∗ R)
  unfold usingPlan at run
  iapply run (fun exit out word => by
    unfold result usingPlan
    iintro ⟨H,⟨%u,%c,%rs,%facts,S,P⟩,T,F⟩
    obtain ⟨rfl,rfl,ready,trace⟩ := facts
    simp only [resume]
    iapply next out u c rs (pair.advance spec share ready trace) trace $$ [$H $S $T $P $F])
    $$ [$H $S $P $T $F]

end Theseus.Library.Mini.History
