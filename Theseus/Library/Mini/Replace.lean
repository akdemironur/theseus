import Theseus.Library.Mini.Payload

/-! Reassemble a vector after writing one live element. A frame law is
needed only outside that element, allowing a simultaneous update of
another disjoint vector. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q u : State} {i j : Nat} {x y : Item} {a : Int}

theorem State.Borrow.fit (hit : q.Borrow i x) (legal : q.Legal) (fits : Fits a) :
    (q.replace i x a).Legal := by
  have same := hit.storage a
  refine ⟨same.size ▸ legal.space,legal.limit,?_,same.sep legal.separate,?_⟩
  · intro y mem
    rcases List.mem_or_eq_of_mem_set mem with old|rfl
    · exact legal.representable y old
    exact fits
  · rw [same.inside_eq]
    exact legal.distinct

theorem State.Borrow.changed (hit : q.Borrow i x)
    (mem : y ∈ (q.replace i x a).items) (sep : separated q.items) :
    y = Tracked.changed x a ∨ y ∈ q.items ∧ (∀ k, y.owns k → ¬x.owns k) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  simp only [replace,List.getElem?_set] at hj
  split at hj
  · rw [ite_eq_left (show i < q.items.length from hit.within)] at hj
    exact .inl (Option.some.inj hj.symm)
  · rename_i ne
    have old : q.Borrow j y := hj
    exact .inr ⟨old.mem,old.apart hit sep (Ne.symm ne)⟩

theorem Ready.rebuild (h : Ready m s q) (same : q.SameStorage u) (ok : u.Legal)
    (items : ∀ y ∈ u.items, ItemAt out u.plan y) (rt : out.constantFloor = none)
    (site : ∀ j, s.owns j → Kept m out j)
    (plan : ∀ j, q.plan.owns j → Kept m out j)
    (table : q.cap ≠ 0 → Kept m out q.table) : Ready out s u := by
  have v := h.vector.transport site rt
  have l := h.layout
  have read : VectorAt out s u := by
    refine ⟨v.layout,?_,?_,?_,?_⟩
    · rw [same.plan]; exact v.plan
    · rw [show u.ptr = q.ptr by simp [State.ptr,same.table]]; exact v.data
    · rw [same.size]; exact v.count
    · rw [same.cap]; exact v.capacity
  have back : Backing out u.table u.items u.cap := by
    have len : u.items.length = q.items.length := same.size
    have slots' := same.slots_eq
    rw [same.cap] at slots'
    rw [same.table,same.cap]
    have old := h.table
    generalize q.table = k, q.items = xs, q.cap = n at old table len slots' ⊢
    cases old with
    | zero =>
      have empty := List.eq_nil_of_length_eq_zero len
      rw [empty]
      exact .zero
    | @live _ b _ _ t =>
      refine Backing.live (b := b) ⟨t.positive,t.legal,by rw [len]; exact t.space,?_⟩
      rw [slots']
      exact t.table.transport (table (Nat.ne_of_gt t.positive)
        (Array.getElem?_eq_some_iff.mp t.table.allocated.present).choose) rt
  refine ⟨⟨v.layout,?_,fun y hy => (items y hy).layout,?_,?_,ok,?_,?_⟩,read,back,items⟩
  · rw [same.plan]; exact l.plan.transport plan rt
  · rw [same.cap,same.table]; exact l.zero
  · rw [same.cap,same.table]
    intro nz
    obtain ⟨_,b,hb,plain⟩ := l.table nz
    exact ⟨rt,b,(table nz (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,plain⟩
  · rw [same.owns,same.plan]; exact l.external
  · rw [same.dynamic]; exact l.distinct

theorem Ready.replace (h : Ready m s q) (hit : q.Borrow i x)
    (fresh : ItemAt out q.plan (Tracked.changed x a)) (fits : Fits a)
    (keep : ∀ j, q.touches s j → ¬x.owns j → Kept m out j) :
    Ready out s (q.replace i x a) := by
  have own (j : Nat) (hj : x.owns j) : q.dynamic j := .inr ⟨x,hit.mem,hj⟩
  have rt := fresh.payload.runtime
  refine h.rebuild (hit.storage a) (hit.fit h.layout.legal fits) ?_ rt ?_ ?_ ?_
  · intro y mem
    rcases hit.changed mem h.layout.legal.separate with rfl|⟨old,away⟩
    · exact fresh
    exact (h.items y old).transport (fun j hj =>
      keep j (.inl (.inr (.inr ⟨y,old,hj⟩))) (away j hj)) rt
  · exact fun j site => keep j (.inl (.inl site))
      (fun atX => h.layout.distinct _ site (own j atX))
  · exact fun j pl => keep j (.inr pl) (fun atX => h.layout.external _ (.inr (own j atX)) pl)
  · exact fun nz => keep _ (.inl (.inr (.inl ⟨nz,rfl⟩)))
      (fun atX => h.layout.legal.distinct ⟨x,hit.mem,atX⟩)

end Theseus.Library.Mini
