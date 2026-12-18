import Theseus.OwnedForest

/-! A one-step frame for arbitrary disjoint trees, checked in both
directions. Only the affected owner can gain or lose member storage.
The check ignores external scalar allocations and writes. -/

namespace Theseus.Owned
open Lifetime

/-- The preserved block includes all fields and scalar contents.
The lexical projection is indexed by address, independently of the
current scope depth during calls and handlers. -/
def Protect (m n : Memory) (r : Nat) : Prop :=
  ∀ i b, m.blocks[i]? = some (some b) → Tracked b →
    (n.blocks[i]? = some (some b) ∧ entries n i = entries m i) ∨
    (Contained m r i ∧ (Forest m → Root m r))

def Frame (m n : Memory) : Prop := ∃ r, Protect m n r ∧ Protect n m r

/-- These conservative comparisons are specific to ordinary scalar and
record fields. No comparison on references is used to infer ownership. -/
private def valueEq : Value → Value → Bool
  | .num i, .num j => i == j
  | .ptr i, .ptr j | .loc i, .loc j => decide (i = j)
  | .uninit, .uninit => true
  | _, _ => false

private theorem valueEq_sound {x y} (h : valueEq x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [valueEq]

private abbrev Cells := Std.TreeMap Nat Value

private def cellsEq (x y : Cells) : Bool :=
  match x.inner.inner, y.inner.inner with
  | .leaf, .leaf => true
  | .inner n i a .leaf .leaf, .inner m j b .leaf .leaf =>
    n == m && i == j && valueEq a b
  | _, _ => false

private theorem cellsEq_sound {x y} (h : cellsEq x y = true) : x = y := by
  have eq : x.inner.inner = y.inner.inner := by
    unfold cellsEq at h
    split at h
    · rename_i left right; rw [left,right]
    · rename_i left right
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [left,right,h.1.1,h.1.2,valueEq_sound h.2]
    · contradiction
  obtain ⟨⟨_,_⟩⟩ := x
  obtain ⟨⟨_,_⟩⟩ := y
  simp only at eq
  cases eq
  rfl

private def fieldsEq : List Member → List Member → Bool
  | [], [] => true
  | f :: fs, g :: gs =>
    f.id == g.id && f.isRef == g.isRef && decide (f.binding = g.binding) &&
    f.offset == g.offset && fieldsEq fs gs
  | _, _ => false

private theorem fieldsEq_sound {x y} (h : fieldsEq x y = true) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [fieldsEq]
  | cons f fs ih =>
    cases y with
    | nil => contradiction
    | cons g gs =>
      cases f; cases g
      simp only [fieldsEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,eq⟩ := h
      rw [ih eq]

private def blockEq (x y : Block) : Bool :=
  x.generation == y.generation && decide (x.phase = y.phase) &&
  decide (x.storage = y.storage) && x.localDecl == y.localDecl && x.owedAt == y.owedAt &&
  decide (x.ty = y.ty) && x.size == y.size && valueEq x.fill y.fill &&
  cellsEq x.cells y.cells && x.scalarPrefix == y.scalarPrefix &&
  x.variants.isNone && y.variants.isNone && fieldsEq x.fields y.fields &&
  x.position == y.position && x.destructor == y.destructor &&
  x.recordBytes == y.recordBytes && x.elements.isNone && y.elements.isNone &&
  decide (x.pending = y.pending) && decide (x.arraySite = y.arraySite) &&
  decide (x.rowSite = y.rowSite) && decide (x.whole = y.whole) &&
  decide (x.derivedRoot = y.derivedRoot) && x.zeroed == y.zeroed

private theorem blockEq_sound {x y} (h : blockEq x y = true) : x = y := by
  cases x; cases y
  simp only [blockEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  simp only [and_assoc] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,a,b,rfl,rfl,rfl,c,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rw [valueEq_sound a,cellsEq_sound b,fieldsEq_sound c]

private def parent (m : Memory) (i : Nat) : Option Nat := do
  let b ← m.blocks[i]?.join
  let (j,_) ← b.position
  let c ← m.blocks[j]?.join
  guard (c.fields.any fun f => !f.isRef && f.binding.any (·.block == i))
  return j

private def anchor (m : Memory) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i =>
    match parent m i with
    | none => i
    | some j => anchor m n j

private theorem anchored (m : Memory) (fuel i : Nat) : Contained m (anchor m fuel i) i := by
  induction fuel generalizing i with
  | zero => exact .self
  | succ n ih =>
    rw [anchor]
    cases h : parent m i with
    | none => exact .self
    | some j =>
      simp [parent,Option.bind_eq_some_iff, Option.any_eq_true, Option.join_eq_some_iff,
        List.any_eq_true,guard] at h
      obtain ⟨_,_,_,_,c,hc,⟨f,mem,ref,a,bind,eq⟩,rfl⟩ := h
      exact extend (ih _) (.field hc ⟨_,mem,a,bind,ref,eq⟩ .self)

private theorem anchor_root {m : Memory} {i : Nat} {b : Block}
    (h : Forest m) (hb : m.blocks[i]? = some (some b)) (tr : Tracked b)
    {fuel : Nat} (bound : i < fuel) : Root m (anchor m fuel i) := by
  induction fuel generalizing i b with
  | zero => omega
  | succ n ih =>
    rcases (h _ _ hb tr).owner with ⟨kind,pos⟩ | ⟨_,j,off,c,pos,lt,hc,ty,f,mem,a,bind,ref,eq⟩
    · have none : parent m i = .none := by simp [parent,hb,pos]
      rw [anchor,none]
      exact ⟨b,hb,tr.resolve_right (by simp [kind]),kind⟩
    · have some : parent m i = .some j := by
        simp [parent,hb,pos,hc,guard]; rw [ite_eq_left ⟨f,mem,ref,by simp [bind,eq]⟩]; rfl
      rw [anchor,some]
      exact ih hc (.inl ty) (by omega)

/-- The first component is the only tree that can authorize a change
to this slot. The second component certifies an exact frame. -/
private def watches (m n : Memory) : List (Nat × Bool) :=
  m.blocks.toList.zipIdx.filterMap fun (entry,i) => do
    let b ← entry
    guard (tracked b)
    return (anchor m m.blocks.size i,
      n.blocks[i]?.join.any fun c => blockEq b c && entries n i == entries m i)

private def permits (xs : List (Nat × Bool)) (r : Nat) : Bool :=
  xs.all fun x => x.1 == r || x.2

/-- Try the first owner, then the first observed change. The fast path
avoids comparing symbolic generation numbers for a single owner. -/
def frame (m n : Memory) : Bool :=
  let xs := watches m n ++ watches n m
  permits xs (xs.head?.map Prod.fst |>.getD 0) ||
    permits xs ((xs.find? (!·.2)).map Prod.fst |>.getD 0)

private theorem protect_of_permits {m n : Memory} {r : Nat}
    (h : permits (watches m n) r = true) : Protect m n r := by
  intro i b hb tr
  have mem : (some b,i) ∈ m.blocks.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb)
  have witness : (anchor m m.blocks.size i, n.blocks[i]?.join.any fun c =>
      blockEq b c && entries n i == entries m i) ∈ watches m n := by
    exact List.mem_filterMap.mpr ⟨_,mem,by simp [tracked_iff.mpr tr,guard]⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ witness) with eq | good
  · have : anchor m m.blocks.size i = r := beq_iff_eq.mp eq
    subst r
    exact .inr ⟨anchored m _ i,fun hf => anchor_root hf hb tr (Array.getElem?_eq_some_iff.mp hb).choose⟩
  · obtain ⟨c,hc,ok⟩ := (Option.any_eq_true _ _).mp good
    obtain ⟨eq,reg⟩ := Bool.and_eq_true_iff.mp ok
    cases blockEq_sound eq
    exact .inl ⟨Option.join_eq_some_iff.mp hc,beq_iff_eq.mp reg⟩

theorem frame_sound {m n : Memory} (h : frame m n = true) : Frame m n := by
  have aux (r : Nat) (ok : permits (watches m n ++ watches n m) r = true) : Frame m n := by
    simp only [permits,List.all_append,Bool.and_eq_true] at ok
    exact ⟨r,protect_of_permits ok.1,protect_of_permits ok.2⟩
  exact (Bool.or_eq_true_iff.mp h).elim (aux _) (aux _)

end Theseus.Owned
