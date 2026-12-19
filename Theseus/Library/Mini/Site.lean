import Theseus.Library.Mini.Model

/-! Identities and state exposed at operation boundaries. The vector, its
plan and the dynamically owned elements are separate objects. A successful
growth can preserve values while replacing all borrowed identities. -/
namespace Theseus.Library.Mini
open Logic

structure Site where
  id : String
  root : Nat
  deriving DecidableEq, Repr

structure Plan where
  id : String
  root : Nat
  deriving DecidableEq, Repr

structure State where
  plan : Plan
  table : Nat
  items : List Item
  cap : Nat
  deriving DecidableEq, Repr

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.owns (s : Site) (j : Nat) := s.root ≤ j ∧ j ≤ s.root+4
def Plan.loc (q : Plan) : Addr := ⟨q.root,0⟩
def Plan.owns (q : Plan) (j : Nat) := q.root ≤ j ∧ j ≤ q.root+3

namespace State

def ptr (q : State) : Addr := ⟨q.table,0⟩
def size (q : State) := q.items.length
def contents (q : State) := values q.items
def empty (p : Plan) : State := ⟨p,0,[],0⟩

def dynamic (q : State) (j : Nat) := (q.cap ≠ 0 ∧ q.table = j) ∨ inside q.items j
def owns (q : State) (s : Site) (j : Nat) := s.owns j ∨ q.dynamic j

structure Legal (q : State) : Prop where
  space : q.size ≤ q.cap
  limit : q.cap ≤ Mini.limit
  representable : ∀ x ∈ q.items, Fits x.value
  separate : separated q.items
  distinct : ¬inside q.items q.table

/-- A valid borrow records the item's identity, value and index. -/
def Borrow (q : State) (i : Nat) (x : Item) := q.items[i]? = some x

variable {q : State} {i : Nat} {x : Item}
theorem Borrow.within (h : q.Borrow i x) : i < q.size :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem Borrow.mem (h : q.Borrow i x) : x ∈ q.items :=
  List.mem_of_getElem? h

theorem Borrow.read (h : q.Borrow i x) : q.contents[i]? = some x.value := by
  unfold Borrow at h
  simp only [contents,values,List.getElem?_map,h,Option.map_some]

theorem Borrow.append (h : q.Borrow i x) (y : Item) :
    Borrow {q with items := q.items ++ [y]} i x := by
  simp only [Borrow,List.getElem?_append_left h.within]
  exact h

theorem Borrow.expired {next : State} (h : q.Borrow i x) (disjoint : apart q.items next.items) :
    ∀ j y, next.Borrow j y → y.loc ≠ x.loc := by
  intro j y b same
  exact disjoint.invalidated h.mem (List.mem_map.mpr ⟨y,b.mem,same⟩)

theorem empty_legal (p : Plan) : (empty p).Legal :=
  ⟨Nat.le_refl _,Nat.zero_le _,by simp [empty],.nil,by simp [empty,inside]⟩

end State
end Theseus.Library.Mini
