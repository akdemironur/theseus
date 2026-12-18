import Theseus.ClassIdentity
import Theseus.NestedSlot

namespace Theseus.Memory

/-- The parent of each ordinary subobject is either this record or
    another block in the same checked traversal. References contribute
    no parent links. The layout need not be contiguous in the store. -/
private theorem record_parent (shape : RecordShape m p fuel a b r ids) (mem : j ∈ ids) :
    ∃ i off c, i ∈ a.block :: ids ∧ i < j ∧ m.blocks[j]? = some (some c) ∧
      c.storage = .member ∧ c.position = some (i, off) := by
  induction fuel generalizing a b r ids with
  | zero => cases shape
  | succ n ih =>
    obtain ⟨_, _, _, _, fields⟩ := shape
    generalize b.fields = fs, r.fields = ts at fields
    induction fields with
    | nil => contradiction
    | @cons f t first fs ts rest head _ tail =>
      rcases List.mem_append.mp mem with here | later
      · cases head with
        | reference => contradiction
        | scalar _ _ edge _ _ _ =>
          obtain rfl := List.mem_singleton.mp here
          exact ⟨_, _, _, List.mem_cons_self, edge.later, edge.present, edge.storage, edge.position⟩
        | record _ _ edge _ _ _ sub =>
          rcases List.mem_cons.mp here with rfl | inside
          · exact ⟨_, _, _, List.mem_cons_self, edge.later, edge.present, edge.storage, edge.position⟩
          · obtain ⟨i, off, c, prior, facts⟩ := ih sub inside
            exact ⟨i, off, c, List.mem_cons_of_mem _ (List.mem_append_left _ prior), facts⟩
      · obtain ⟨i, off, c, prior, facts⟩ := tail later
        refine ⟨i, off, c, ?_, facts⟩
        rcases List.mem_cons.mp prior with rfl | inside
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ inside)

theorem NestedSlot.parent {m : Memory} {x : ClassKey} {id name : String}
    (slot : NestedSlot p m id name x xs) (mem : j ∈ xs) :
    ∃ i off c, i ∈ x.addr.block :: xs ∧ i < j ∧ m.blocks[j]? = some (some c) ∧
      c.storage = .member ∧ c.position = some (i, off) := by
  obtain ⟨_, ⟨_, tree, _⟩⟩ := slot
  exact record_parent tree mem

private theorem nested_root {m : Memory} {x : ClassKey} {id name : String}
    (slot : NestedSlot p m id name x xs) :
    ∃ b, m.blocks[x.addr.block]? = some (some b) ∧ b.storage = .auto := by
  cases slot with
  | owned owner _ =>
    cases owner with
    | localSlot _ hb _ _ _ _ kind => exact ⟨_, hb, kind⟩

/-- No automatic object can occur as an ordinary member of a checked
    nested class, regardless of any reference bindings into that object. -/
theorem NestedSlot.not_auto {m : Memory} {x : ClassKey} {id name : String}
    (slot : NestedSlot p m id name x xs) (hb : m.blocks[j]? = some (some c))
    (kind : c.storage = .auto) : j ∉ xs := by
  intro mem
  obtain ⟨_, _, _, _, _, found, member, _⟩ := slot.parent mem
  rw [hb] at found
  cases found
  rw [kind] at member
  contradiction

/-- Following the stored parent position from any shared block must
    terminate at the same automatic root. The induction decreases by
    allocation index, independently of field order or nesting depth. -/
theorem NestedSlot.unique_root {m : Memory} {x y : ClassKey} {id name id' name' : String}
    (sx : NestedSlot p m id name x xs) (sy : NestedSlot p m id' name' y ys)
    (left : j ∈ x.addr.block :: xs) (right : j ∈ y.addr.block :: ys) :
    x.addr.block = y.addr.block := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases List.mem_cons.mp left with rfl | left
    · obtain ⟨_, hb, kind⟩ := nested_root sx
      exact (List.mem_cons.mp right).resolve_right (sy.not_auto hb kind)
    rcases List.mem_cons.mp right with rfl | right
    · obtain ⟨_, hb, kind⟩ := nested_root sy
      exact (sx.not_auto hb kind left).elim
    obtain ⟨i, _, _, il, lt, hx, _, px⟩ := sx.parent left
    obtain ⟨k, _, _, kr, _, hy, _, py⟩ := sy.parent right
    rw [hx] at hy
    cases hy
    obtain rfl := (Prod.mk.inj (Option.some.inj (px.symm.trans py))).1
    exact ih i lt il kr

/-- Distinct complete objects have disjoint ordinary storage at every
    depth. A reference member may still denote part of the other tree. -/
theorem NestedSlot.disjoint {m : Memory} {x y : ClassKey} {id name id' name' : String}
    (sx : NestedSlot p m id name x xs) (sy : NestedSlot p m id' name' y ys)
    (distinct : x.addr.block ≠ y.addr.block) :
    ∀ j, j ∈ x.addr.block :: xs → j ∉ y.addr.block :: ys :=
  fun _ left right => distinct (sx.unique_root sy left right)

/-- The same separation holds against the single level of ordinary
    scalar storage selected by a flat class transition. -/
theorem NestedSlot.disjoint_flat {m : Memory} {x y : ClassKey} {id name id' name' : String}
    (sx : NestedSlot p m id name x xs) (sy : ClassSlot p m id' name' y)
    (distinct : x.addr.block ≠ y.addr.block) (root : m.blocks[y.addr.block]? = some (some b)) :
    ∀ j, j ∈ x.addr.block :: xs → ¬(j = y.addr.block ∨ ownsField b j = true) := by
  have no : y.addr.block ∉ x.addr.block :: xs := by
    cases sy with
    | localSlot _ hb _ _ _ _ auto =>
      exact fun mem => (List.mem_cons.mp mem).elim (fun eq => distinct eq.symm) (sx.not_auto hb auto)
  intro j left overlap
  obtain ⟨c, found, coordinate⟩ := sy.coordinate root overlap
  apply no
  rw [← coordinate]
  rcases List.mem_cons.mp left with rfl | member
  · cases sx with
    | owned owner _ =>
      cases owner with
      | localSlot _ hb _ _ _ _ _ _ _ _ _ pos =>
        rw [hb] at found
        cases found
        simp [pos]
  · obtain ⟨_, _, _, prior, _, hx, _, px⟩ := sx.parent member
    rw [hx] at found
    cases found
    simpa [px] using prior

end Theseus.Memory
