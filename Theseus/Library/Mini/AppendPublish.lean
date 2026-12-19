import Theseus.Library.Mini.AppendUpdate

/-! Publish a freshly constructed element by storing its pointer and
increasing the vector length. These two writes are nonthrowing. -/
namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {p : Program}
  {t : Block} {k : Code} {vs : Stack} {j : Nat}

def targets (s : Site) (q : State) (j : Nat) := q.table = j ∨ s.count.block = j

theorem target (space : q.size < q.cap) (hit : targets s q j) : q.owns s j := by
  rcases hit with eq|rfl
  · exact .inr (.inl ⟨by omega,eq⟩)
  · exact .inl s.ownsCount

theorem stored (h : Ready m s q) (plan : PlanAt m q.plan b)
    (item : ItemAt m q.plan x) (fresh : ∀ j, x.owns j → ¬q.touches s j)
    (space : q.size < q.cap) (fits : Fits x.value)
    (tab : LiveTable m q.table t q.items q.cap) :
    let mid := bind m q t x
    let out := increase mid s q x
    VectorAt mid s q ∧ (q.push x).Legal ∧ Changes m out 0 (targets s q) ∧
      Ready out s (q.push x) ∧ PlanAt out q.plan b := by
  have legal := h.layout.legal.push space fits (fun j own dyn => fresh j own (.inl (.inr dyn)))
  have dyn : q.dynamic q.table := .inl ⟨by omega,rfl⟩
  have diff (j) (own : s.owns j) : q.table ≠ j := by
    rintro rfl
    exact h.layout.distinct _ own dyn
  have disjoint (j) (own : s.owns j) : ¬(q.push x).dynamic j := by
    rintro (tbl|items)
    · exact h.layout.distinct j own (.inl tbl)
    · rcases State.inside_push.mp items with old|new
      · exact h.layout.distinct j own (.inr old)
      · exact fresh j new (.inl (.inl own))
  have external (j) (own : (q.push x).owns s j) : ¬q.plan.owns j := by
    rcases State.owns_push.mp own with old|new
    · exact h.layout.external _ old
    · exact fun hit => fresh j new (.inr hit)
  let mid := bind m q t x
  let last := increase mid s q x
  have store := tab.table.slot _ _ (slots_spare (Nat.le_refl _) space)
  have change : Changes m mid 0 (fun j => q.table = j) := Changes.write store _ rfl
  have v : VectorAt mid s q :=
    h.vector.transport (fun j own lt => change.same j lt (diff j own)) h.runtime
  have bump : Changes mid last 0 (fun j => s.count.block = j) := Changes.write v.count _ rfl
  have all : Changes m last 0 (targets s q) :=
    (change.widen (V := targets s q) (fun _ eq => .inl eq)).trans (bump.widen (fun _ eq => .inr eq))
  have after : PlanAt last q.plan b := plan.transport (fun j own lt =>
    all.same j lt (fun hit => h.layout.external _ (target space hit) own)) h.runtime
  refine ⟨v,legal,all,
    Ready.build (vector v) after.layout ?_ ?_ legal external disjoint,after⟩
  · have printed := tab.push space x
    refine Backing.transport (.live printed) (bump.same _ ?_ (Ne.symm (diff _ s.ownsCount))) h.runtime
    rw [change.size]
    exact h.present (.inl (.inr dyn))
  · intro y hy
    have before : ItemAt m q.plan y := by
      have mem : y ∈ q.items ∨ y = x := by simpa [State.push] using hy
      rcases mem with mem|rfl
      · exact h.items y mem
      · exact item
    refine before.transport ?_ h.runtime
    intro j owns lt
    have member : inside (q.push x).items j := ⟨y,hy,owns⟩
    apply all.same j lt
    rintro (rfl|rfl)
    · exact legal.distinct member
    · exact disjoint _ s.ownsCount (.inr member)

theorem publish (h : Ready m s q) (ctx : Context m s q) (plan : PlanAt m q.plan b)
    (item : ItemAt m q.plan x) (fresh : ∀ j, x.owns j → ¬q.touches s j)
    (space : q.size < q.cap) (fits : Fits x.value)
    (tab : LiveTable m q.table t q.items q.cap) :
    ∃ out, To p (.live (assign k) (.ptr x.loc :: vs) m.enter) (.live (exit k) vs out) ∧
      Changes m out 0 (targets s q) ∧ Ready out s (q.push x) ∧ PlanAt out q.plan b := by
  obtain ⟨v,legal,all,after,paid⟩ := stored h plan item fresh space fits tab
  let mid := bind m q t x
  have store := tab.table.slot _ _ (slots_spare (Nat.le_refl _) space)
  have change : Changes m mid 0 (fun j => q.table = j) := Changes.write store _ rfl
  have localCtx : Context mid s q := by
    obtain ⟨j,look,nz,free,pres⟩ := ctx.bound
    exact ⟨j,look,nz,free,(change.same j (Array.getElem?_eq_some_iff.mp pres).choose
      (fun eq => free (.inl (.inr (.inl ⟨by omega,eq⟩))))).trans pres⟩
  exact ⟨_,(write h.vector ctx tab space).trans (increment v localCtx legal _ _),all,after,paid⟩

theorem spare (h : Ready m s q) (space : q.size < q.cap) :
    ∃ t, LiveTable m q.table t q.items q.cap := by
  have get : ∀ {j xs cap}, Backing m j xs cap → xs.length < cap → ∃ t, LiveTable m j t xs cap := by
    intro j xs cap backed room
    cases backed with
    | zero => omega
    | live table => exact ⟨_,table⟩
  exact get h.table space

end Theseus.Library.Mini.Append
