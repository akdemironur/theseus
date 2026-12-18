import Theseus.Syntax

namespace Theseus

/-- N4861 [class.union]/2,6 and [basic.life]/1. A single shared slot
    holds at most one scalar member. The owner block determines storage
    identity. Its member generation distinguishes successive lifetimes. -/
structure UnionData where
  fields : List Param
  generation : Nat := 0
  active : Option (String × Int) := none
  deriving Repr, Inhabited

namespace UnionData

/-- The caller checks the field declaration and the owner's lifetime.
    Two members of the same type can still have different identities. -/
inductive Read (u : UnionData) (field : String) : Option Int → Prop where
  | live : u.active = some (field, n) → Read u field (some n)
  | empty : u.active = none → Read u field none
  | other : u.active = some (previous, n) → previous ≠ field → Read u field none

/-- A switch implicitly creates a fresh member before the scalar store.
    The two actions have no observable intermediate point in this fragment. -/
inductive Store (u : UnionData) (field : String) (n : Int) : UnionData → Prop where
  | first : u.active = none →
      Store u field n {u with generation := u.generation + 1, active := some (field, n)}
  | write : u.active = some (field, old) →
      Store u field n {u with active := some (field, n)}
  | switch : u.active = some (previous, old) → previous ≠ field →
      Store u field n {u with generation := u.generation + 1, active := some (field, n)}

def read (u : UnionData) (field : String) : Option Int := do
  let (selected, value) ← u.active
  if selected = field then some value else none

def store (u : UnionData) (field : String) (n : Int) : UnionData :=
  let same := u.active.map Prod.fst = some field
  { u with generation := if same then u.generation else u.generation + 1,
           active := some (field, n) }

theorem store_fields (u : UnionData) (field : String) (n : Int) :
    (u.store field n).fields = u.fields := rfl

theorem read_iff : Read u field out ↔ u.read field = out := by
  constructor
  · intro h
    cases h with
    | live h | empty h => simp [read, h]
    | other h ne => simp [read, h, ne]
  · rintro rfl
    rcases h : u.active with _ | ⟨previous, n⟩
    · simp only [read, h]
      exact .empty h
    by_cases eq : previous = field
    · subst previous
      simpa [read, h] using Read.live h
    · simpa [read, h, eq] using Read.other h eq

theorem store_iff : Store u field n out ↔ u.store field n = out := by
  constructor
  · intro h
    cases h with
    | first h | write h => simp [store, h]
    | switch h ne => simp [store, h, ne]
  · rintro rfl
    rcases h : u.active with _ | ⟨previous, old⟩
    · simpa [store, h] using Store.first (field := field) (n := n) h
    by_cases eq : previous = field
    · subst previous
      simpa [store, h] using Store.write (n := n) h
    · simpa [store, h, eq] using Store.switch (n := n) h eq

variable {u : UnionData}

theorem read_some_iff : u.read field = some n ↔ u.active = some (field, n) := by
  rw [← read_iff]
  exact ⟨fun h => by cases h; assumption, Read.live⟩

theorem exclusive (ha : u.read a = some x) (hb : u.read b = some y) : a = b ∧ x = y :=
  Prod.mk.inj (Option.some.inj ((read_some_iff.mp ha).symm.trans (read_some_iff.mp hb)))

theorem read_store (u : UnionData) (field : String) (n : Int) :
    (u.store field n).read field = some n :=
  read_some_iff.mpr rfl

theorem read_other (u : UnionData) (n : Int) (ne : field ≠ other) :
    (u.store field n).read other = none :=
  read_iff.mp (.other rfl ne)

theorem overwrite (h : u.read field = some old) (n : Int) :
    (u.store field n).generation = u.generation := by
  simp [store, read_some_iff.mp h]

theorem activate (h : u.read field = none) (n : Int) :
    (u.store field n).generation = u.generation + 1 := by
  cases read_iff.mpr h with
  | empty h => simp [store, h]
  | other h ne => simp [store, h, ne]

/-- Switching away from a field and then reactivating it never restores
    the earlier member identity, even if both values are identical. -/
theorem reactivate (h : u.read field = some old) (ne : field ≠ other) (n m : Int) :
    ((u.store other n).store field m).generation = u.generation + 2 := by
  rw [activate (read_other u n ne.symm), activate (read_iff.mp (.other (read_some_iff.mp h) ne))]

end UnionData
end Theseus
