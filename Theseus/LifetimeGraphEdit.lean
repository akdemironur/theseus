import Theseus.LifetimeGraph

/-! The record graph depends only on the metadata below. Construction may
add edges at a fresh destination, but all old links must survive. -/
namespace Theseus.Lifetime

structure SameLayout (b c : Block) : Prop where
  ty : b.ty = c.ty
  storage : b.storage = c.storage
  generation : b.generation = c.generation
  position : b.position = c.position
  size : b.size = c.size
  fields : b.fields = c.fields
  whole : b.whole = c.whole
  pending : b.pending = c.pending
  elements : b.elements = c.elements

variable {m out : Memory} {i : Nat} {a : Addr} {b c : Block}
  {ns : List String} {fs : List Member}

theorem SameLayout.refl (b : Block) : SameLayout b b := by constructor <;> rfl

theorem SameLayout.record (lay : SameLayout b c) : IsRecord b ↔ IsRecord c := by
  simp only [IsRecord, lay.ty]

private def Extends (m out : Memory) : Prop :=
  ∀ (i : Nat) b, m.blocks[i]? = some (some b) → IsRecord b →
    ∃ c, out.blocks[i]? = some (some c) ∧ SameLayout {b with fields := c.fields} c ∧
      b.fields ⊆ c.fields

private theorem copy_info (orig : RecordInfo m i b) (ext : Extends m out)
    (lay : SameLayout {b with fields := c.fields} c)
    (added : ∀ f ∈ c.fields, f ∉ b.fields → f.isRef = false →
      ∃ j d, f.binding = some ⟨j,0⟩ ∧ i < j ∧ out.blocks[j]? = some (some d) ∧
        IsRecord d ∧ d.storage = .member ∧ d.position = some (i,f.offset)) :
    RecordInfo out i c := by
  refine ⟨orig.nz, lay.size.symm.trans orig.size, lay.generation.symm.trans orig.gen,
    lay.whole.symm.trans orig.whole, lay.elements.symm.trans orig.elements,
    lay.pending.symm.trans orig.pending, ?_, ?_⟩
  · rw [← lay.storage, ← lay.position]
    rcases orig.owner with auto | ⟨mem, j, off, p, pos, lt, here, recP, f, field, props⟩
    · exact .inl auto
    obtain ⟨p', there, same, sub⟩ := ext _ _ here recP
    exact .inr ⟨mem, j, off, p', pos, lt, there, same.record.mp recP, f, sub field, props⟩
  · intro f field obj
    by_cases old : f ∈ b.fields
    · obtain ⟨j, d, bind, lt, here, recD, mem, pos⟩ := orig.children f old obj
      obtain ⟨d', there, same, _⟩ := ext _ _ here recD
      exact ⟨j, d', bind, lt, there, same.record.mp recD,
        same.storage.symm.trans mem, same.position.symm.trans pos⟩
    · exact added f field old obj

private theorem assemble (h : Heap m)
    (back : ∀ (i : Nat) c, out.blocks[i]? = some (some c) → IsRecord c →
      RecordInfo out i c ∧
        (c.storage = .auto → ∃ b, m.blocks[i]? = some (some b) ∧ IsRecord b ∧ b.storage = .auto)) :
    Heap out := by
  refine ⟨fun i c here recC => (back i c here recC).1, ?_⟩
  intro i x j y hx rx ax hy ry ay
  obtain ⟨b, hb, rb, ab⟩ := (back _ _ hx rx).2 ax
  obtain ⟨c, hc, rc, ac⟩ := (back _ _ hy ry).2 ay
  exact h.unique _ _ _ _ hb rb ab hc rc ac

theorem Heap.map (h : Heap m)
    (forth : ∀ (i : Nat) b, m.blocks[i]? = some (some b) → IsRecord b →
      ∃ c, out.blocks[i]? = some (some c) ∧ SameLayout b c)
    (back : ∀ (i : Nat) c, out.blocks[i]? = some (some c) → IsRecord c →
      ∃ b, m.blocks[i]? = some (some b) ∧ SameLayout b c) : Heap out := by
  have ext : Extends m out := by
    intro i b here recB
    obtain ⟨c, there, lay⟩ := forth i b here recB
    exact ⟨c, there, by rw [← lay.fields]; exact lay, by rw [lay.fields]; exact List.Subset.refl _⟩
  apply assemble h
  intro i c there recC
  obtain ⟨b, here, lay⟩ := back i c there recC
  have recB := lay.record.mpr recC
  refine ⟨copy_info (h.info i b here recB) ext ?_ ?_,
    fun auto => ⟨b, here, recB, lay.storage.trans auto⟩⟩
  · rw [← lay.fields]; exact lay
  · intro f mem no
    exact False.elim (no (lay.fields.symm ▸ mem))

theorem Heap.scopes (h : Heap m) (same : out.blocks = m.blocks) : Heap out := by
  apply h.map
  · exact fun _ _ here _ => ⟨_, by rw [same]; exact here, .refl _⟩
  · exact fun _ _ here _ => ⟨_, by rw [same] at here; exact here, .refl _⟩

theorem Heap.push (h : Heap m) (same : out.blocks = m.blocks.push (some b))
    (non : ¬ IsRecord b) : Heap out := by
  apply h.map
  · intro i x here _
    have lt := (Array.getElem?_eq_some_iff.mp here).choose
    exact ⟨x, by simp [same, Array.getElem?_push, Nat.ne_of_lt lt, here], .refl _⟩
  · intro i x there recX
    by_cases eq : i = m.blocks.size
    · rw [same, eq, Array.getElem?_push_size] at there
      cases there
      contradiction
    · exact ⟨x, by simpa [same, Array.getElem?_push, eq] using there, .refl _⟩

theorem Heap.clear (h : Heap m) (here : m.blocks[i]? = some (some b))
    (same : out.blocks = m.blocks.setIfInBounds i none) (non : ¬ IsRecord b) : Heap out := by
  apply h.map
  · intro j x old recX
    by_cases eq : i = j
    · rw [← eq, here] at old
      cases old
      contradiction
    · exact ⟨x, by simp [same, eq, old], .refl _⟩
  · intro j x there _
    by_cases eq : i = j
    · simp [same, ← eq, (Array.getElem?_eq_some_iff.mp here).choose] at there
    · exact ⟨x, by simpa [same, eq] using there, .refl _⟩

theorem Heap.set (h : Heap m) (here : m.blocks[i]? = some (some b))
    (same : out.blocks = m.blocks.setIfInBounds i (some c)) (lay : SameLayout b c) :
    Heap out := by
  have now : out.blocks[i]? = some (some c) := by
    simp [same, (Array.getElem?_eq_some_iff.mp here).choose]
  apply h.map
  · intro j x old _
    by_cases eq : i = j
    · subst j; rw [here] at old; cases old; exact ⟨_, now, lay⟩
    · exact ⟨x, by simp [same, eq, old], .refl _⟩
  · intro j x there _
    by_cases eq : i = j
    · subst j; rw [now] at there; cases there; exact ⟨_, here, lay⟩
    · exact ⟨x, by simpa [same, eq] using there, .refl _⟩

private theorem from_field (slots : Slots out a i ns fs) {f : Member} (mem : f ∈ fs) :
    ∃ j n off, i ≤ j ∧ f = slot n j off ∧ out.blocks[j]? = some (some (freshBlock a n off)) := by
  induction slots with
  | nil => cases mem
  | cons here _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, _, _, Nat.le_refl _, rfl, here⟩
    obtain ⟨j, n, off, le, eq, atJ⟩ := ih tail
    exact ⟨j, n, off, by omega, eq, atJ⟩

private theorem from_index (slots : Slots out a i ns fs) {j : Nat} (le : i ≤ j)
    (lt : j < i + ns.length) :
    ∃ n off, slot n j off ∈ fs ∧ out.blocks[j]? = some (some (freshBlock a n off)) := by
  induction slots with
  | nil => simp at lt; omega
  | @cons i n off ns fs here _ ih =>
    by_cases eq : j = i
    · subst j; exact ⟨n, off, .head _, here⟩
    simp only [List.length_cons] at lt
    obtain ⟨n', off', field, atJ⟩ := ih (by omega) (by omega)
    exact ⟨n', off', .tail _ field, atJ⟩

/-- Opening a fresh record adds exactly its direct fields. The old owner
keeps its parent, and no earlier record can point into the new interval. -/
theorem Heap.open (h : Heap m) (here : m.blocks[a.block]? = some (some b))
    (recB : IsRecord b) (empty : b.fields = []) (owner : out.blocks[a.block]? = some (some c))
    (lay : SameLayout {b with fields := fs} c) (slots : Slots out a m.blocks.size ns fs)
    (count : out.blocks.size = m.blocks.size + ns.length)
    (old : ∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?) :
    Heap out := by
  have earlier := (Array.getElem?_eq_some_iff.mp here).choose
  have fields : fs = c.fields := lay.fields
  have ext : Extends m out := by
    intro j x present _
    by_cases eq : j = a.block
    · rw [eq, here] at present
      cases present
      exact ⟨c, eq.symm ▸ owner, by rw [← fields]; exact lay, by simp [empty]⟩
    · exact ⟨x, (old j (Array.getElem?_eq_some_iff.mp present).choose eq).trans present,
        .refl _, List.Subset.refl _⟩
  apply assemble h
  intro j x present recX
  by_cases eq : j = a.block
  · subst j
    rw [owner] at present
    cases present
    refine ⟨copy_info (h.info _ _ here recB) ext ?_ ?_,
      fun auto => ⟨_, here, recB, lay.storage.trans auto⟩⟩
    · rw [← fields]; exact lay
    · intro f mem _ _
      rw [← fields] at mem
      obtain ⟨k, n, off, le, rfl, atK⟩ := from_field slots mem
      exact ⟨k, _, rfl, by omega, atK, ⟨n, rfl⟩, rfl, rfl⟩
  by_cases lt : j < m.blocks.size
  · have prev := (old j lt eq).symm.trans present
    refine ⟨copy_info (h.info j x prev recX) ext (.refl _) ?_,
      fun auto => ⟨_, prev, recX, auto⟩⟩
    intro _ mem no
    contradiction
  have within := (Array.getElem?_eq_some_iff.mp present).choose
  obtain ⟨n, off, mem, atJ⟩ := from_index slots (j := j) (by omega) (by omega)
  rw [atJ] at present
  cases present
  refine ⟨⟨by omega, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · exact .inr ⟨rfl, a.block, off, c, rfl, by omega, owner, lay.record.mp recB,
      slot n j off, fields ▸ mem, rfl, rfl, rfl⟩
  · intro _ mem
    cases mem
  · intro auto
    cases auto

end Theseus.Lifetime
