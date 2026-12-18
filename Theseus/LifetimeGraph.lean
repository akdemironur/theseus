import Theseus.LifetimeRelease

/-! The ownership graph is read from memory. Both directions of every
ordinary field edge are checked against the stored parent and offset.
The automatic root may be absent, but there is at most one. -/
namespace Theseus.Lifetime

def IsRecord (b : Block) : Prop := ∃ n, b.ty = some (.record n)

structure RecordInfo (m : Memory) (i : Nat) (b : Block) : Prop where
  nz : i ≠ 0
  size : b.size = 1
  gen : b.generation = 0
  whole : b.whole = none
  elements : b.elements = none
  pending : b.pending = none
  owner : (b.storage = .auto ∧ b.position = none) ∨
    (b.storage = .member ∧ ∃ j off parent, b.position = some (j, off) ∧ j < i ∧
      m.blocks[j]? = some (some parent) ∧ IsRecord parent ∧
      ∃ f ∈ parent.fields, f.isRef = false ∧ f.binding = some ⟨i,0⟩ ∧ f.offset = off)
  children : ∀ f ∈ b.fields, f.isRef = false →
    ∃ j c, f.binding = some ⟨j,0⟩ ∧ i < j ∧ m.blocks[j]? = some (some c) ∧
      IsRecord c ∧ c.storage = .member ∧ c.position = some (i,f.offset)

structure Heap (m : Memory) : Prop where
  info : ∀ i b, m.blocks[i]? = some (some b) → IsRecord b → RecordInfo m i b
  unique : ∀ (i : Nat) (b : Block) (j : Nat) (c : Block),
    m.blocks[i]? = some (some b) → IsRecord b → b.storage = .auto →
    m.blocks[j]? = some (some c) → IsRecord c → c.storage = .auto → i = j

def NoRecords (m : Memory) : Prop :=
  ∀ (i : Nat) (b : Block), m.blocks[i]? = some (some b) → ¬IsRecord b

variable {m : Memory} {a : Addr} {i j : Nat} {b : Block}

theorem Heap.empty (none : NoRecords m) : Heap m :=
  ⟨fun i b present ty => (none i b present ty).elim,
   fun i b _ _ present ty => (none i b present ty).elim⟩

/-- A single reserved automatic record, before member storage is created. -/
theorem Heap.start (only : ∀ (j : Nat) (c : Block), m.blocks[j]? = some (some c) →
    IsRecord c → j = i ∧ c = b)
    (nz : i ≠ 0) (size : b.size = 1) (gen : b.generation = 0)
    (whole : b.whole = none) (elements : b.elements = none) (pending : b.pending = none)
    (kind : b.storage = .auto) (pos : b.position = none) (fields : b.fields = []) :
    Heap m := by
  constructor
  · intro j c present ty
    obtain ⟨rfl,rfl⟩ := only _ _ present ty
    exact ⟨nz, size, gen, whole, elements, pending, .inl ⟨kind,pos⟩, by simp [fields]⟩
  · intro j c k d hj cj _ hk ck _
    exact (only _ _ hj cj).1.trans (only _ _ hk ck).1.symm

private theorem RecordInfo.link (h : RecordInfo m i b) (edge : FieldLink b.fields j) :
    i < j ∧ ∃ c, m.blocks[j]? = some (some c) ∧ IsRecord c := by
  obtain ⟨f, mem, x, bind, ref, rfl⟩ := edge
  obtain ⟨k, c, eq, lt, slot, ty, _⟩ := h.children f mem ref
  rw [bind] at eq
  cases eq
  exact ⟨lt,c,slot,ty⟩

private theorem tree_of_room (h : Heap m) (entry : m.blocks[i]? = some (some b))
    (record : IsRecord b) (n : Nat) (room : m.blocks.size ≤ i + n) :
    RecordStorage m i := by
  induction n generalizing i b with
  | zero =>
    have lt := (Array.getElem?_eq_some_iff.mp entry).choose
    omega
  | succ n ih =>
    have info := h.info _ _ entry record
    refine .node entry info.whole info.pending info.elements (fun j e => (info.link e).1) ?_
    intro j e
    obtain ⟨lt,c,slot,ty⟩ := info.link e
    exact ih slot ty (by omega)

theorem Heap.tree (h : Heap m) (entry : m.blocks[i]? = some (some b)) (record : IsRecord b) :
    RecordStorage m i :=
  tree_of_room h entry record m.blocks.size (by omega)

private theorem extend (path : Contained m i j) {k : Nat}
    (extra : Contained m j k) : Contained m i k := by
  induction path with
  | self => exact extra
  | field here edge _ ih => exact .field here edge (ih extra)

/-- Each positioned child has an actual incoming field. Following these
fields towards earlier allocations reaches the one automatic root. -/
theorem Heap.root (h : Heap m) (entry : m.blocks[j]? = some (some b)) (ty : IsRecord b) :
    ∃ i c, m.blocks[i]? = some (some c) ∧ IsRecord c ∧ c.storage = .auto ∧ Contained m i j := by
  induction j using Nat.strongRecOn generalizing b with
  | ind j ih =>
    rcases (h.info _ _ entry ty).owner with ⟨auto,_⟩ | ⟨_,k,_,parent,_,lt,slot,tag,f,mem,ref,bind,_⟩
    · exact ⟨_,_,entry,ty,auto,.self⟩
    · obtain ⟨i,c,found,isRecord,kind,path⟩ := ih k lt slot tag
      exact ⟨i,c,found,isRecord,kind,extend path (.field slot ⟨f,mem,_,bind,ref,rfl⟩ .self)⟩

theorem Heap.contains (h : Heap m) (root : m.blocks[i]? = some (some b))
    (record : IsRecord b) (kind : b.storage = .auto) {c : Block}
    (entry : m.blocks[j]? = some (some c)) (ty : IsRecord c) : Contained m i j := by
  obtain ⟨k,d,found,isRecord,auto,path⟩ := h.root entry ty
  rw [h.unique _ _ _ _ root record kind found isRecord auto]
  exact path

open Memory

private theorem retire_subset {src : Array (Option Block)} (fuel : Nat)
    (bs : Array (Option Block)) (i : Nat)
    (same : ∀ (j : Nat) (b : Block), bs[j]? = some (some b) → src[j]? = some (some b)) :
    ∀ (j : Nat) (b : Block), (retire fuel bs i)[j]? = some (some b) → src[j]? = some (some b) := by
  let keeps := fun xs : Array (Option Block) =>
    ∀ (j : Nat) (b : Block), xs[j]? = some (some b) → src[j]? = some (some b)
  have clear (xs : Array (Option Block)) (i : Nat) (h : keeps xs) :
      keeps (xs.setIfInBounds i none) := by
    intro j b hb
    by_cases eq : i = j
    · subst i
      by_cases lt : j < xs.size <;> simp [lt] at hb
    · exact h j b (by simpa [eq] using hb)
  induction fuel generalizing bs i with
  | zero => exact same
  | succ fuel ih =>
    rw [retire]
    split
    · exact same
    · exact same
    · rename_i owner _
      refine List.foldlRecOn (motive := keeps) owner.fields _ ?_ ?_
      · refine Array.foldl_induction (fun _ xs => keeps xs) ?_ ?_
        · cases owner.whole with
          | none => exact clear _ _ same
          | some view => exact clear _ _ (clear _ _ same)
        · intro j xs h
          exact ih xs _ h
      · intro xs h f _
        cases f.binding with
        | none => exact h
        | some child =>
          cases f.isRef
          · exact ih xs child.block h
          · exact h

theorem before_endRecord (a : Addr)
    (present : (m.endRecord (.loc a)).blocks[i]? = some (some b)) :
    m.blocks[i]? = some (some b) :=
  retire_subset (src := m.blocks) m.blocks.size m.blocks a.block
    (fun _ _ eq => eq) i b present

/-- The store contains no record block after releasing its automatic
root. Construction may have stopped at any point in the ownership tree. -/
theorem Heap.release (h : Heap m) (entry : m.blocks[a.block]? = some (some b))
    (record : IsRecord b) (kind : b.storage = .auto) : NoRecords (m.endRecord (.loc a)) := by
  intro j c now ty
  have path := h.contains entry record kind (before_endRecord a now) ty
  have dead := (h.tree entry record).released (a := a) path
  rw [now] at dead
  cases dead

private theorem noRecords_expire (none : NoRecords m) (j : Nat) : NoRecords (m.expire j) :=
  fun i b now => none i b (before_endRecord ⟨j,0⟩ now)

theorem NoRecords.leave (none : NoRecords m) : NoRecords m.leave := by
  rw [Memory.leave]
  split
  · exact none
  · rename_i s rest _
    refine List.foldlRecOn (motive := NoRecords) s.owned _ none ?_
    intro acc h i _
    split
    · exact h
    · exact noRecords_expire h i

theorem NoRecords.endException (none : NoRecords m) (obj : Value) :
    NoRecords (m.endException obj) := by
  unfold Memory.endException
  split <;> try exact none
  split <;> try exact none
  split
  · exact noRecords_expire none _
  · exact none

end Theseus.Lifetime
