import Theseus.Owned

/-! Frame and registration consequences of the local conditions. -/
namespace Theseus.Owned
open Lifetime

variable {m n : Memory} {r i j : Nat} {b : Block}

theorem entries_iff {d : String} :
    d ∈ entries m i ↔ m.scheduled ⟨i,0⟩ d = true := by
  constructor
  · intro h
    obtain ⟨s,mem,hs⟩ := List.mem_flatMap.mp h
    split at hs
    · rename_i owned
      obtain ⟨⟨e,obj⟩,edge,eq⟩ := List.mem_filterMap.mp hs
      refine List.any_eq_true.mpr ⟨s,mem,Bool.and_eq_true_iff.mpr ⟨owned,?_⟩⟩
      cases obj <;> try contradiction
      rename_i a
      obtain ⟨j,k⟩ := a
      cases k <;> try contradiction
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact List.any_eq_true.mpr ⟨_,edge,by
        change (e == e && (i == i && (0 : Nat) == 0)) = true
        simp⟩
    · contradiction
  · intro h
    obtain ⟨s,mem,hs⟩ := List.any_eq_true.mp h
    obtain ⟨owned,ok⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨⟨e,obj⟩,edge,eq⟩ := List.any_eq_true.mp ok
    refine List.mem_flatMap.mpr ⟨s,mem,?_⟩
    simp only [owned,↓reduceIte]
    refine List.mem_filterMap.mpr ⟨_,edge,?_⟩
    obtain ⟨rfl,loc⟩ := Bool.and_eq_true_iff.mp eq |>.imp_left beq_iff_eq.mp
    cases obj <;> try contradiction
    rename_i a
    obtain ⟨j,k⟩ := a
    change (j == i && k == 0) = true at loc
    simp at loc
    obtain ⟨rfl,rfl⟩ := loc
    simp

theorem Node.automatic (h : Node m i b) (kind : b.storage = .auto)
    (phase : b.phase = .live ∨ b.phase = .destroying ∨ b.phase = .ended) :
    b.localDecl.isSome ∧ (m.scopes.flatMap Scope.owned).count i = 1 ∧
    ∃ d, entries m i = [d] ∧ m.scheduled ⟨i,0⟩ d = true := by
  have ok := h.registered
  have info : b.localDecl.isSome ∧ (m.scopes.flatMap Scope.owned).count i = 1 ∧
      (entries m i).length = 1 := by
    rcases phase with ph | ph | ph <;>
      simp [registration,kind,ph] at ok <;> exact ⟨ok.1.1.1,ok.1.2,ok.2⟩
  obtain ⟨decl,owner,len⟩ := info
  obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp len
  exact ⟨decl,owner,d,hd,entries_iff.mp (by simp [hd])⟩

/-- Transfer switches a live child from a lexical action to an installed
destructor. Both at once, or neither, violate the local rule. -/
theorem Node.member (h : Node m i b) (kind : b.storage = .member)
    (ty : IsRecord b) (phase : b.phase = .live) :
    (b.destructor = none ∧ ∃ d, entries m i = [d] ∧ m.scheduled ⟨i,0⟩ d = true) ∨
    (b.destructor.isSome ∧ entries m i = [] ∧ i ∉ m.scopes.flatMap Scope.owned) := by
  have ok := h.registered
  cases dtor : b.destructor with
  | none =>
    simp [registration,kind,phase,ty,dtor] at ok
    obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp ok
    exact .inl ⟨rfl,d,hd,entries_iff.mp (by simp [hd])⟩
  | some d =>
    simp [registration,kind,phase,ty,dtor] at ok
    exact .inr ⟨rfl,by simpa using ok⟩

structure Preserved (m n : Memory) (r : Nat) : Prop where
  same : ∀ j b, Contained m r j → m.blocks[j]? = some (some b) →
    n.blocks[j]? = some (some b) ∧ entries n j = entries m j

theorem Preserved.registrations (h : Preserved m n r) (desc : Contained m r i)
    (present : m.blocks[i]? = some (some b)) (d : String) :
    n.scheduled ⟨i,0⟩ d = m.scheduled ⟨i,0⟩ d := by
  apply Bool.eq_iff_iff.mpr
  rw [← entries_iff, ← entries_iff, (h.same _ _ desc present).2]

theorem Preserved.paths (h : Preserved m n r) (path : Contained m r i) : Contained n r i := by
  suffices ∀ j, Contained m r j → Contained m j i → Contained n j i from this r .self path
  clear path
  intro j prior p
  induction p with
  | self => exact .self
  | field here edge _ ih =>
    exact .field (h.same _ _ prior here).1 edge (ih (extend prior (.field here edge .self)))

theorem Preserved.owner (h : Preserved m n r) (path : Owns m r i) : Owns n r i := by
  obtain ⟨⟨_,here,ty,kind⟩,path⟩ := path
  exact ⟨⟨_,(h.same _ _ .self here).1,ty,kind⟩,h.paths path⟩

theorem Preserved.trans (h : Preserved m n r) (more : Preserved n out r) :
    Preserved m out r := by
  constructor
  intro j b path present
  obtain ⟨now,reg⟩ := h.same _ _ path present
  obtain ⟨later,reg'⟩ := more.same _ _ (h.paths path) now
  exact ⟨later,reg'.trans reg⟩

theorem Protect.other (h : Protect m n r) (fm : Forest m) (root : Root m i)
    (ne : i ≠ r) : Preserved m n i := by
  constructor
  intro j b path present
  obtain ⟨_,hb,ty,kind⟩ := root
  obtain ⟨_,hc,tr,_⟩ := fm.descendant path hb (.inl ty)
  rw [present] at hc
  cases hc
  rcases h _ _ present tr with good | ⟨p,rroot⟩
  · exact good
  · exact (ne (fm.separated ⟨⟨_,hb,ty,kind⟩,path⟩ ⟨rroot fm,p⟩)).elim

/-- All but at most one complete tree have identical storage, contents,
lifetime identities, child bindings and outstanding lexical actions. -/
theorem Frame.one_tree (h : Frame m n) (fm : Forest m) :
    ∃ r, ∀ i, Root m i → i ≠ r → Preserved m n i := by
  obtain ⟨r,keep,_⟩ := h
  exact ⟨r,fun _ root ne => keep.other fm root ne⟩

theorem Frame.disjoint (h : Frame m n) (fm : Forest m) (own : Owns m r j)
    (present : m.blocks[j]? = some (some b))
    (changed : n.blocks[j]? ≠ some (some b) ∨ entries n j ≠ entries m j)
    (root : Root m i) (ne : i ≠ r) : Preserved m n i := by
  obtain ⟨q,keep⟩ := h.one_tree fm
  have eq : r = q := by
    apply Classical.byContradiction
    intro different
    have same := (keep _ own.1 different).same _ _ own.2 present
    exact changed.elim (· same.1) (· same.2)
  exact keep _ root (eq ▸ ne)

/-- Account for *both* sides of a real release. The storage of the
failed or destroyed tree becomes tombstones, and every distinct tree
retains its slots and scheduled registrations. -/
theorem Frame.release (fm : Forest m) (root : Root m r)
    (h : Frame m (m.endRecord (.loc ⟨r,0⟩))) :
    (∀ j, Contained m r j → (m.endRecord (.loc ⟨r,0⟩)).blocks[j]? = some none) ∧
    ∀ i, Root m i → i ≠ r → Preserved m (m.endRecord (.loc ⟨r,0⟩)) i := by
  have hb := root.choose_spec.1
  have dead := fm.release ⟨root,.self⟩
  exact ⟨fun j path => fm.release ⟨root,path⟩,
    fun _ => h.disjoint fm ⟨root,.self⟩ hb (.inl (by rw [dead]; simp))⟩

end Theseus.Owned
