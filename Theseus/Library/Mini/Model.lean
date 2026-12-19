import Theseus.Library.Mini.Public
import Theseus.Logic.Rules

/-! Index and growth laws for a table of live pointer slots.
A null spare slot owns no element. Each element has its own identity. -/
namespace Theseus.Library.Mini
open Logic

structure Item where
  root : Nat
  value : Int
  deriving Repr, DecidableEq

def Item.loc (x : Item) : Addr := ⟨x.root,0⟩
def Item.owns (x : Item) (j : Nat) := x.root ≤ j ∧ j ≤ x.root+2

def values (xs : List Item) := xs.map Item.value
def slots (xs : List Item) (cap : Nat) : List Addr :=
  xs.map Item.loc ++ List.replicate (cap-xs.length) .null

def inside (xs : List Item) (j : Nat) := ∃ x ∈ xs, x.owns j
def apart (xs ys : List Item) := ∀ j, inside xs j → ¬inside ys j
def separated (xs : List Item) := xs.Pairwise (fun a b => ∀ j, a.owns j → ¬b.owns j)

def grow (n : Nat) := min limit (if 2*n = 0 then 1 else 2*n)

variable {xs ys : List Item} {x y : Item} {i j n cap : Nat}

theorem grow_bounds (space : n < limit) : n < grow n ∧ grow n ≤ limit := by
  unfold grow
  split <;> omega

theorem grow_fits (space : n < limit) : Fits (2*(n : Int)) ∧ Fits (grow n : Int) := by
  have le := (grow_bounds space).2
  unfold limit at *
  unfold Fits
  omega

theorem byte_bounds (legal : cap ≤ limit) :
    cap < 2^32 ∧ 8*cap < 2^63 ∧ ∀ i ≤ cap, 8*i ≤ 8*cap ∧ (8*i)%8 = 0 := by
  unfold limit at legal
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  exact ⟨by omega,by simp⟩

theorem slots_length (space : xs.length ≤ cap) : (slots xs cap).length = cap := by
  simp [slots]; omega

theorem slots_live (atIndex : xs[i]? = some x) (cap : Nat) :
    (slots xs cap)[i]? = some x.loc := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [slots,List.getElem?_append_left (by simpa using hi)]
  simp [atIndex]

theorem slots_spare (lo : xs.length ≤ i) (hi : i < cap) : (slots xs cap)[i]? = some .null := by
  rw [slots,List.getElem?_append_right (by simpa using lo)]
  simp [List.getElem?_replicate_of_lt (by omega : i-xs.length < cap-xs.length)]

theorem slots_push (space : xs.length < cap) (x : Item) :
    (slots xs cap).set xs.length x.loc = slots (xs ++ [x]) cap := by
  simp only [slots,List.set_append_right (s := xs.map Item.loc) xs.length x.loc (by simp),List.length_map,List.map_append,
    List.map_cons,List.map_nil,List.length_append,List.length_singleton,Nat.sub_self]
  rw [show cap-xs.length = (cap-(xs.length+1))+1 by omega,List.replicate_succ]
  simp

theorem slots_pop (space : xs.length < cap) (x : Item) :
    (slots (xs ++ [x]) cap).set xs.length .null = slots xs cap := by
  rw [← slots_push space,List.set_set]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (slots_spare (Nat.le_refl _) space)
  rw [← eq, List.set_getElem_self lt]

theorem slots_nonnull (positive : ∀ x ∈ xs, x.root ≠ 0) (hi : i < cap) :
    (slots xs cap)[i]? ≠ some .null ↔ i < xs.length := by
  constructor
  · exact fun ne => Nat.lt_of_not_ge (fun lo => ne (slots_spare lo hi))
  · intro lt
    rw [slots_live (List.getElem?_eq_getElem lt)]
    exact fun eq => positive _ (List.getElem_mem lt) (congrArg Addr.block (Option.some.inj eq))

theorem separated.distinct (h : separated xs) : (xs.map Item.root).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    rintro mem
    obtain ⟨y,inList,eq⟩ := List.mem_map.mp mem
    exact head y inList x.root ⟨Nat.le_refl _,by omega⟩ (by unfold Item.owns; omega)

theorem apart.invalidated (h : apart xs ys) (borrow : x ∈ xs) :
    x.loc ∉ ys.map Item.loc := by
  rintro hit
  obtain ⟨z,mem,same⟩ := List.mem_map.mp hit
  have eq : z.root = x.root := congrArg Addr.block same
  exact h x.root ⟨x,borrow,Nat.le_refl _,by omega⟩ ⟨z,mem,by unfold Item.owns; omega⟩

end Theseus.Library.Mini
