import Theseus.MemoryLaws
import Theseus.LifetimeStorage

/-! Complete storage release, including failed and never-started slots.
A reference contributes no edge. Traversal only requires increasing block
numbers. Distinct siblings and unique parents are unnecessary for release. -/

namespace Theseus.Lifetime
open Memory

def OwnsBlock (f : Member) (j : Nat) : Prop :=
  ∃ a, f.binding = some a ∧ f.isRef = false ∧ a.block = j

def FieldLink (fs : List Member) (j : Nat) : Prop :=
  ∃ f ∈ fs, OwnsBlock f j

/-- Every reachable block is ordinary record storage, and each owned
field is in a later block. No phase or destructor check is required. -/
inductive RecordStorage (m : Memory) : Nat → Prop where
  | node : m.blocks[i]? = some (some b) →
      b.whole = none → b.pending = none → b.elements = none →
      (∀ j, FieldLink b.fields j → i < j) →
      (∀ j, FieldLink b.fields j → RecordStorage m j) → RecordStorage m i

/-- Reflexive containment along the actual bindings before release. -/
inductive Contained (m : Memory) : Nat → Nat → Prop where
  | self : Contained m i i
  | field : m.blocks[i]? = some (some b) → FieldLink b.fields j →
      Contained m j k → Contained m i k

namespace Release

private abbrev Store := Array (Option Block)

/-- Outside active recursion frames, each cleared owner has already
cleared its direct fields. Positions refer to the original store. -/
private def Closed (m : Memory) (active : Nat → Prop) (bs : Store) : Prop :=
  ∀ i b, ¬active i → m.blocks[i]? = some (some b) →
    bs[i]? = some (some b) ∨ (bs[i]? = some none ∧ ∀ j, FieldLink b.fields j → bs[j]? = some none)

variable {m : Memory} {active : Nat → Prop} {bs : Store} {i j fuel : Nat}

private theorem clear_dead (i : Nat) (h : bs[j]? = some none) :
    (bs.setIfInBounds i none)[j]? = some none := by
  by_cases eq : i = j
  · subst i
    simp [(Array.getElem?_eq_some_iff.mp h).choose]
  · simpa [eq] using h

private theorem push (h : Closed m active bs) (i : Nat) :
    Closed m (fun j => active j ∨ j = i) (bs.setIfInBounds i none) := by
  intro j b free here
  obtain ⟨outside, ne⟩ := not_or.mp free
  rcases h j b outside here with same | ⟨dead, done⟩
  · exact .inl (by simpa [Ne.symm ne] using same)
  · exact .inr ⟨clear_dead i dead, fun t edge => clear_dead i (done _ edge)⟩

private def visit (fuel : Nat) (bs : Store) (f : Member) : Store :=
  match f.binding with
  | some a => if f.isRef then bs else retire fuel bs a.block
  | none => bs

private theorem visit_dead (f : Member) (fuel : Nat) (dead : bs[i]? = some none) :
    (visit fuel bs f)[i]? = some none := by
  unfold visit
  split
  · split
    · exact dead
    · exact retire_preserves_tombstone _ _ _ _ dead
  · exact dead

private theorem sweep (fs : List Member) (h : Closed m active bs)
    (step : ∀ j, FieldLink fs j → ∀ acc, Closed m active acc →
      Closed m active (retire fuel acc j) ∧ (retire fuel acc j)[j]? = some none) :
    let out := fs.foldl (visit fuel) bs
    Closed m active out ∧
    (∀ j, FieldLink fs j → out[j]? = some none) ∧
    (∀ j : Nat, bs[j]? = some none → out[j]? = some none) := by
  induction fs generalizing bs with
  | nil => exact ⟨h, by simp [FieldLink], fun _ dead => dead⟩
  | cons f fs ih =>
    have first : Closed m active (visit fuel bs f) ∧
        ∀ j, OwnsBlock f j → (visit fuel bs f)[j]? = some none := by
      unfold visit
      cases eq : f.binding with
      | none => exact ⟨h, by simp [OwnsBlock, eq]⟩
      | some a =>
        cases ref : f.isRef with
        | true => exact ⟨h, by simp [OwnsBlock, ref]⟩
        | false =>
          have result := step a.block ⟨f,.head _,a,eq,ref,rfl⟩ bs h
          exact ⟨result.1, by simpa [OwnsBlock, eq, ref] using result.2⟩
    obtain ⟨done, rest, keep⟩ := ih first.1 (by
      rintro j ⟨x, mem, edge⟩
      exact step j ⟨x,.tail _ mem,edge⟩)
    refine ⟨done, ?_, fun _ dead => keep _ (visit_dead f fuel dead)⟩
    rintro j ⟨x, mem, edge⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact keep _ (first.2 _ edge)
    · exact rest _ ⟨_,mem,edge⟩

private theorem release (tree : RecordStorage m i) (h : Closed m active bs)
    (lower : ∀ j, i ≤ j → ¬active j) (enough : m.blocks.size ≤ i + fuel) :
    Closed m active (retire fuel bs i) ∧ (retire fuel bs i)[i]? = some none := by
  induction tree generalizing active bs fuel with
  | @node i b present whole pending elements later _ ih =>
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [retire]
      rcases h i b (lower _ (Nat.le_refl _)) present with current | ⟨dead, _⟩
      · simp only [current, whole, pending, elements]
        have here : (bs.setIfInBounds i none)[i]? = some none := by
          simp [(Array.getElem?_eq_some_iff.mp current).choose]
        obtain ⟨after, children, keep⟩ := sweep (fuel := fuel) b.fields (push h i) (by
          intro j link acc valid
          have lt := later j link
          exact ih j link valid (fun k le => not_or.mpr ⟨lower k (by omega), by omega⟩)
            (by omega))
        refine ⟨?_, keep i here⟩
        intro j c outside link
        by_cases eq : j = i
        · subst j
          rw [present] at link
          cases link
          exact .inr ⟨keep i here, children⟩
        · exact after j c (not_or.mpr ⟨outside,eq⟩) link
      · rw [dead]
        exact ⟨h,dead⟩

private theorem descendants (h : Closed m (fun _ => False) bs)
    (path : Contained m i j) (dead : bs[i]? = some none) :
    bs[j]? = some none := by
  induction path with
  | self => exact dead
  | field here edge _ ih =>
    rcases h _ _ id here with same | ⟨_, done⟩
    · rw [dead] at same
      cases same
    · exact ih (done _ edge)

end Release

open Release

/-- The semantic recursion bound suffices for every increasing path.
The entire tree is retired even when some fields were never live. -/
theorem RecordStorage.released {m : Memory} {a : Addr} {j : Nat}
    (tree : RecordStorage m a.block) (path : Contained m a.block j) :
    (m.endRecord (.loc a)).blocks[j]? = some none := by
  have start : Closed m (fun _ => False) m.blocks := fun _ _ _ p => .inl p
  obtain ⟨closed,dead⟩ := release (fuel := m.blocks.size) tree start (by simp) (by omega)
  exact descendants closed path dead

/-- Invert the real end instruction at an automatic root. The same
argument covers a failed constructor and a returned destructor. -/
theorem RecordStorage.endObject {m : Memory} {a : Addr} {b : Block} {p : Program}
    {mode : Policy} {k : Code} {vs : Stack} {t : State}
    (tree : RecordStorage m a.block)
    (entry : m.blocks[a.block]? = some (some b)) (kind : b.storage = .auto)
    (step : Step p mode (.live (.endObject (.loc a) :: k) vs m) t) :
    ∃ out, t = .live k vs out ∧ ∀ j, Contained m a.block j → out.blocks[j]? = some none := by
  cases step with
  | endObject edge =>
    cases edge with
    | nested found storage =>
      rw [entry] at found
      cases found
      rw [kind] at storage
      contradiction
    | release => exact ⟨_, rfl, fun _ path => tree.released path⟩

end Theseus.Lifetime
