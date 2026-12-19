import Theseus.Applications.OwnerEffects
namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework

variable {m out : Memory} {s d : Site} {q r : Point} {n : Nat} {W : Nat → Prop}

theorem keep (h : Ready m s q) (n : Nat) :
    Ready (Method.padded m n) s q :=
  h.transport h.runtime (fun _ lt _ => Object.holes_at lt n)

theorem same (m : Memory) (n : Nat) :
    Post m (Method.padded m n) n (fun _ => False) none := by
  have h := Changes.holes m n (fun _ => False)
  exact ⟨rfl,h.size,fun _ lt nw _ => h.same _ lt nw,h.retired,by simp,
    fun j b _ hb => h.shape j b hb⟩

/-- Writes after reclaiming storage must not touch the old allocation.
All other slots and every new tombstone follow from the write effect. -/
theorem discharged (old : Target m q) (disjoint : ∀ j, W j → q ≠ some j)
    (h : Changes (dropped m q) out n W) : Post m out n W q := by
  have size := dropped_size m q
  refine ⟨h.scopes.trans (dropped_scopes m q),h.size.trans (congrArg (· + n) size),
    fun j lt nw ne => (h.same j (size.symm ▸ lt) nw).trans (dropped_other m ne),
    fun j ge lt => h.retired j (size.symm ▸ ge) lt,
    fun j eq => h.dead j ((validTarget old).expired eq),?_⟩
  intro j b write hb
  exact h.shape _ b ((dropped_other _ (disjoint _ write)).trans hb)

theorem updated (h : Ready m s q) (old : Target m r)
    (separate : ∀ j, r = some j → ¬s.ownsBlock j) (z : Point) (n : Nat) :
    Post m (Method.padded (update (dropped m r) s q z) n) n (· = s.member) r := by
  refine discharged old (fun _ eq freed => separate _ freed (.inr eq)) ?_
  have cell := h.cell.transport (dropped_other m
    (show r ≠ some s.member from fun eq => separate _ eq (.inr rfl))) (dropped_runtime h.runtime r)
  simpa only [Nat.zero_add,Method.padded,update] using (Changes.write (W := (· = s.member)) cell (ptr z) rfl).trans
    (Changes.holes _ n _)

theorem exchange (h : Ready m s q) (fresh : Target m r)
    (apart : ∀ j, q = some j → r ≠ some j) :
    Ready (update (dropped m q) s q r) s r := by
  have old := frame h.layout (fun j own => dropped_other m (outside h j own))
  have location := h.cell.transport (dropped_other m (outside h s.member (.inr rfl)))
    (dropped_runtime h.runtime q)
  have current := location.after (ptr_shape r)
  refine ⟨⟨old.nz,old.before,?_,⟨_,current.present⟩⟩,current,?_⟩
  · simp [update,put,Site.field,Ne.symm (Nat.ne_of_lt old.before),old.header]
  refine fresh.transport ?_
  intro j eq _
  subst r
  have diff : s.member ≠ j := fun e => h.layout.outside fresh (.inr e.symm)
  simp [update,put,Site.field,diff,dropped_other m (show q ≠ some j from fun eq => apart j eq rfl)]

theorem keepTarget (old : Target m q) (l : Unique.Layout m s) (r v : Point) :
    Target (update m s r v) q := by
  refine old.transport ?_
  intro j eq _
  subst q
  have diff : s.member ≠ j := fun e => l.outside old (.inr e.symm)
  simp [update,put,Site.field,diff]

theorem keepSource (h : Ready m s q) (l : Unique.Layout m d)
    (distinct : s.root ≠ d.root) (r v : Point) : Ready (update m d r v) s q := by
  refine h.transport h.runtime ?_
  intro j _ touch
  have diff : d.member ≠ j := by
    intro eq
    rcases touch with own|rfl
    · exact h.layout.separate l distinct own (.inr eq.symm)
    · exact l.outside h.target (.inr eq.symm)
  simp [update,put,Site.field,diff]

variable {mid : Memory} {u v : Nat → Prop}

theorem beforeWrite (first : Changes m mid 0 (fun j => v j))
    (change : Unique.Post mid out n u q) (separate : ∀ j, v j → q ≠ some j) :
    Unique.Post m out n (fun j => u j ∨ v j) q := by
  have size : mid.blocks.size = m.blocks.size := first.size
  refine ⟨change.scopes.trans first.scopes,change.size.trans (congrArg (· + n) size),
    fun j lt nw keep => (change.other j (size.symm ▸ lt) (fun h => nw (.inl h)) keep).trans
      (first.same j lt (fun h => nw (.inr h))),
    fun j ge lt => change.retired j (size.symm ▸ ge) lt,change.freed,?_⟩
  intro j b w present
  obtain ⟨cells,atMid⟩ := first.shape _ _ present
  by_cases affected : u j
  · exact change.changed j {b with cells} affected atMid
  · have lt := (Array.getElem?_eq_some_iff.mp atMid).choose
    have diff := separate j (w.resolve_left affected)
    exact ⟨cells,(change.other _ lt affected diff).trans atMid⟩

theorem transferState (dst : Ready m s q) (src : Ready m d r)
    (ne : s.root ≠ d.root) (apart : ∀ j, q = some j → r ≠ some j) :
    let out := Method.padded (transferred m s d q r) 5
    Ready out s r ∧ Ready out d none ∧
      Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) q := by
  intro out
  have before := keepSource dst src.layout ne r none
  have after := exchange before (keepTarget src.target src.layout r none) apart
  have post := updated before before.target (fun j eq own => outside before j own eq) r 5
  have empty := src.write (r := none) trivial
  refine ⟨keep after 5,empty.transport (keep after 5).runtime ?_,?_⟩
  · rintro j lt (own|eq)
    · apply post.other j lt
      · exact fun writes => dst.layout.separate src.layout ne (.inr writes) own
      · rintro rfl
        exact src.layout.outside dst.target own
    · cases eq
  · apply beforeWrite (Changes.write (W := (· = d.member)) src.cell (ptr none) rfl) post
    rintro j rfl rfl
    exact src.layout.outside dst.target (.inr rfl)

end Theseus.Applications.Owner
