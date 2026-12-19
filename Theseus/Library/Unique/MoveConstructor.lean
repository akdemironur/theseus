import Theseus.Library.Unique.MoveStart

/-! Move construction transfers the original target through the actual
release call. The source remains live and its pointer becomes null. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {m : Memory} {d : Site} {q : Point}
  {i : Info} {k : Code} {vs : Stack}

private theorem cleared (h : Pending f m) (src : Ready m d q) (prior : d.member < f.bs.size) :
    Pending f (set m d q none) := by
  exact ⟨h.nz,h.scopes,by simp [set,put,Site.field,Nat.ne_of_lt prior,h.root],src.runtime⟩

private theorem completed (h : Pending f m) (src : Ready m d q) (prior : d.member < f.bs.size) :
    let out := f.published (set m d q none) q 3
    Created f m out 4 (· = d.member) ∧ Ready out (f.site m) q ∧ Ready out d none := by
  intro out
  have change : Changes m (set m d q none) 0 (· = d.member) :=
    Changes.write src.cell (ptr none) rfl
  have size : (set m d q none).blocks.size = m.blocks.size := change.size
  have pending := cleared h src prior
  have created := pending.created q 3
  have field : Ready (set m d q none) d none := src.write (r := none) trivial
  have target := src.target.update src.layout q none
  have site : f.site (set m d q none) = f.site m := by simp only [Fresh.site,size]
  refine ⟨⟨created.scopes,created.runtime,created.size.trans (congrArg (·+4) size),?_,?_,?_⟩,?_,?_⟩
  · intro j lt ne outside
    exact (created.other j (size.symm ▸ lt) ne id).trans (change.same j lt outside)
  · intro j high low
    exact created.retired j (size.symm ▸ high) low
  · intro j b eq old
    subst j
    rw [show out.blocks[d.member]? = (set m d q none).blocks[d.member]? from
      created.other d.member field.layout.bound (Nat.ne_of_lt prior) id]
    exact change.shape _ _ old
  · rw [← site]
    exact pending.published_ready target 3
  · refine field.transport created.runtime ?_
    intro j lt own
    refine created.other j lt ?_ id
    have before := src.layout.before
    rcases own with (rfl | rfl) | bad
    · exact Nat.ne_of_lt (Nat.lt_trans before prior)
    · exact Nat.ne_of_lt prior
    · cases bad

theorem move (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (src : Ready m d q) (prior : d.member < f.bs.size) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 4 ≤ 2^31) :
    ∃ out, To p (.live (f.tail i moveName k) (.loc d.loc :: vs) m) (.live k vs out) ∧
      Created f m out 4 (· = d.member) ∧ Ready out (f.site m) q ∧ Ready out d none := by
  have valid : (Fresh.moveArg d).valid (f.started m) :=
    ⟨_,(Fresh.staged h src prior).layout.element⟩
  have pending := cleared h src prior
  refine ⟨_,?_,completed h src prior⟩
  refine (Fresh.launch (fn := moveName) (arg := Fresh.moveArg d)
    (e := Source.releaseAt "10:47" "d2") (order := [0]) (vs := vs)
    link h type (Source.move_def link) (.inr (.inr rfl)) rfl valid
    (show m.blocks.size + 2 ≤ 2^31 from by omega)).trans ?_
  refine (Fresh.initializeMove link h src prior ordinary room).trans ?_
  refine (Fresh.store (n := 2) (arg := Fresh.moveArg d) pending
      (by change "d2" ≠ "this"; decide)).trans ?_
  exact Fresh.complete pending (by decide) (src.target.update src.layout q none) (.inr rfl)

end Theseus.Library.Unique
