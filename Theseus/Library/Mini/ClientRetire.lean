import Theseus.Library.Mini.ClientExit

/-! Reclaim all remaining blocks. The two sources share the plan
with the vector. Each local destructor therefore returns the plan at
its updated budget, while its companion owners stay framed. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m out : Memory}
  {ptr : Saved} {p : Program} {γ : GName} {k : Code} {vs : Stack} {w : Word} {Φ : Post}
  {x : Item} {s : Site} {b : Budget} {R : Assertion} {id : String} {n : Nat}
  {F : Nat → Prop}

theorem Remaining.shrink
    (prior : Remaining m (fun j => q.touches s j ∨ x.owns j ∨ F j))
    (size : out.blocks.size = m.blocks.size+1) (hole : out.blocks[m.blocks.size]? = some none)
    (dead : ∀ j, x.owns j → out.blocks[j]? = some none)
    (same : ∀ j, j < m.blocks.size → ¬x.owns j → ¬q.plan.owns j → out.blocks[j]? = m.blocks[j]?) :
    Remaining out (fun j => q.touches s j ∨ F j) := by
  intro j blk live
  by_cases own : q.touches s j
  · exact .inl own
  by_cases stale : x.owns j
  · cases (dead j stale).symm.trans live
  have lt : j < m.blocks.size := by
    have := (Array.getElem?_eq_some_iff.mp live).choose
    apply Nat.lt_of_not_ge
    intro ge
    rw [show j = m.blocks.size by omega,hole] at live; cases live
  rw [same j lt stale (fun plan => own (.inr plan))] at live
  exact .inr (((prior _ _ live).resolve_left own).resolve_left stale)

theorem removeSource (spec : Spec p c) (live : c.v.live s q m) (plan : c.pv.live q.plan m)
    (source : c.lv.live m q.plan x id) (away : ∀ j, x.owns j → ¬q.touches s j)
    (legal : b.Legal) (room : m.blocks.size + 1 ≤ 2^31)
    (prior : Remaining m (fun j => q.touches s j ∨ x.owns j ∨ F j))
    (next : ∀ out, c.v.live s q out → c.pv.live q.plan out →
      out.scopes = m.scopes → out.blocks.size = m.blocks.size+1 →
      Remaining out (fun j => q.touches s j ∨ F j) →
      (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.plan.owns j → out.blocks[j]? = m.blocks[j]?) →
      heap γ out ∗ usingPlan c.v c.pv γ s q b.record ∗ R ⊢
        wp p (.live k vs out) (w ++ [x.entry]) Φ) :
    heap γ m ∗ usingPlan c.v c.pv γ s q b ∗ c.lv.own γ q.plan x ∗ R ⊢
      wp p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m) w Φ := by
  have rule := spec.locals.destroy (γ := γ) (k := k) (vs := vs) source plan
    (fun j own plan => away j own (.inr plan)) legal room
  unfold usingPlan at *
  iintro ⟨W,⟨V,B⟩,X,F⟩
  iapply rule w Φ iprop(c.v.own γ s q ∗ R) (fun e out word => by
    iintro ⟨W,⟨%facts,B⟩,V,F⟩
    obtain ⟨rfl,rfl,current,scopes,size,hole,dead,same⟩ := facts
    have after := spec.shared.restore live current (fun j lt own =>
      same j lt (fun former => away j former (.inl own)) (spec.shared.disjoint live j own))
    have tail := next out after current scopes size (prior.shrink size hole dead same) same
    unfold Item.entry at tail
    simp only [resume]
    iapply tail $$ [$W $V $B $F]) $$ [$W $B $X $V $F]

theorem Remaining.reclaim {A B : Nat → Prop}
    (prior : Remaining m (fun j => A j ∨ B j))
    (step : Reclaim m out n (fun j => A j ∨ B j) A) : Remaining out B := by
  intro j block present
  by_cases old : j < m.blocks.size
  · by_cases hit : A j
    · cases (step.freed _ hit).symm.trans present
    by_cases rest : B j
    · exact rest
    have eq := step.same j old (fun either => either.elim hit rest)
    exact (prior _ _ (eq.symm.trans present)).resolve_left hit
  · cases (step.holes j (Nat.le_of_not_gt old)
      (Array.getElem?_eq_some_iff.mp present).choose).symm.trans present

theorem Remaining.complete {A : Nat → Prop}
    (prior : Remaining m A) (step : Reclaim m out n A A) : EmptyScope.reclaimed out := by
  intro j block present
  have start : Remaining m (fun j => A j ∨ False) := fun j b live => .inl (prior j b live)
  exact start.reclaim (step.mono (fun _ hit => .inl hit) (fun _ hit => hit)) j block present

theorem releaseVector (spec : Spec p c) (live : c.v.live s q m) (plan : c.pv.live q.plan m)
    (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31)
    (prior : Remaining m (q.touches s))
    (next : ∀ out word, out.scopes = m.scopes → EmptyScope.reclaimed out →
      heap γ out ⊢ wp p (.live k vs out) word Φ) :
    heap γ m ∗ usingPlan c.v c.pv γ s q b ⊢
      wp p (.live (.destroy dtorName (.loc s.loc) :: .destroy "" (.loc q.plan.loc) :: k) vs m) w Φ := by
  refine BIBase.Entails.trans
    (Q := iprop(heap γ m ∗ usingPlan c.v c.pv γ s q b ∗ emp)) ?_ ?_
  · iintro ⟨W,V⟩; iframe
  apply Destructor.use spec.destroy live plan legal room
  intro mid plan' step _ _
  apply PlanDestructor.use spec.dropPlan plan'
  intro out last _
  have endState := (Remaining.reclaim (A := q.owns s) (B := q.plan.owns) prior step).complete last
  iintro ⟨W,-⟩
  iapply next out _ (last.scopes.trans step.scopes) endState $$ W

theorem close (spec : Spec p c) (h : Frame c g d (some ptr) q m)
    (legal : b.Legal) (room : m.blocks.size + 2*q.size + 4 ≤ 2^31)
    (next : ∀ out word, out.scopes = [{}] → EmptyScope.reclaimed out →
      heap γ out ⊢ wp p (.live k vs out) word Φ) :
    heap γ m ∗ c.loan γ d q b ∗ d.sources c γ q.plan ∗ ptr.rights γ ⊢
      wp p (.live (.leave :: k) vs m) w Φ := by
  obtain ⟨live,plan,left,right,prior⟩ := h.dropSaved
  have order := h.order
  refine BIBase.Entails.trans ?_ (Frame.releaseSaved (γ := γ)
    (R := iprop(c.loan γ d q b ∗ c.lv.own γ q.plan d.second ∗ c.lv.own γ q.plan d.first))
    spec h ?_)
  · unfold Owners.sources
    iintro ⟨W,V,⟨Y,X⟩,P⟩; iframe
  unfold scheduled
  simp only [List.cons_append,List.nil_append]
  apply removeSource spec live plan right h.second_safe legal (by rw [Dynamic.released_size]; omega) prior
  intro mid current plan' scopes size cover same
  have lt : mid.blocks.size = m.blocks.size+1 := by rw [size,Dynamic.released_size]
  have surviving := c.lv.extend left (out := mid)
    (fun j lt own => same j lt (by unfold Item.owns at own ⊢; omega)
      (fun plan => h.first_safe j own (.inr plan))) (c.v.runtime current)
  have rest : Remaining mid (fun j => q.touches d.site j ∨ d.first.owns j ∨ False) := by
    intro j blk there
    exact (cover _ _ there).imp_right Or.inl
  refine BIBase.Entails.trans (Q := iprop(heap γ mid ∗ usingPlan c.v c.pv γ d.site q b.record ∗
    c.lv.own γ q.plan d.first ∗ emp)) ?_ ?_
  · iintro ⟨W,V,X⟩; iframe
  apply removeSource spec current plan' surviving h.first_safe legal.record (by omega) rest
  intro after vector budget scopes' size' alive _
  have latest : Remaining after (q.touches d.site) :=
    fun _ _ there => (alive _ _ there).resolve_right (fun f => f)
  refine BIBase.Entails.trans ?_ (releaseVector (γ := γ) spec vector budget legal.record.record (by omega) latest ?_)
  · iintro ⟨W,V,-⟩; iframe
  intro out word final done
  have ends : out.scopes = [d.named g q.plan (some ptr),{}] :=
    final.trans (scopes'.trans (scopes.trans h.scopes))
  refine To.wp (t := .live k vs out.leave) (Segment.one rfl rfl) ?_
  rw [EmptyScope.leave ends done]
  refine BIBase.Entails.trans ?_ (next {out with scopes := [{}]} word rfl done)
  exact heap.transport (fun _ _ there => there) rfl

end Theseus.Library.Mini.Caller
