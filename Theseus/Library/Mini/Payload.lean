import Theseus.Library.Mini.Occupied
import Theseus.Library.Mini.TrackedMoveAPI

/-! Replacing a payload in place leaves the ordered identities, pointer
slots and allocation footprint unchanged. Only the item at the selected
index requires a new value proof. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

namespace State

def replace (q : State) (i : Nat) (x : Item) (a : Int) :=
  {q with items := q.items.set i (Tracked.changed x a)}

structure SameStorage (q u : State) : Prop where
  plan : u.plan = q.plan
  table : u.table = q.table
  cap : u.cap = q.cap
  roots : u.items.map Item.root = q.items.map Item.root

variable {q u v : State} {i j : Nat} {x y : Item} {a : Int} {s : Site}

theorem Borrow.storage (hit : q.Borrow i x) (a : Int) :
    q.SameStorage (q.replace i x a) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [replace,List.map_set,Tracked.changed]
  have hi : i < (q.items.map Item.root).length := by simpa
  simpa using List.set_getElem_self hi

theorem Borrow.apart (hit : q.Borrow i x) (other : q.Borrow j y)
    (sep : separated q.items) (ne : i ≠ j) (k : Nat) : x.owns k → ¬y.owns k := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp other
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact List.pairwise_iff_getElem.mp sep _ _ hi hj lt k
  exact fun hx hy => List.pairwise_iff_getElem.mp sep _ _ hj hi gt k hy hx

namespace SameStorage

theorem refl (q : State) : q.SameStorage q := ⟨rfl,rfl,rfl,rfl⟩

theorem trans (h : q.SameStorage u) (g : u.SameStorage v) : q.SameStorage v :=
  ⟨g.plan.trans h.plan,g.table.trans h.table,g.cap.trans h.cap,g.roots.trans h.roots⟩

theorem size (h : q.SameStorage u) : u.size = q.size := by
  simpa [State.size] using congrArg List.length h.roots

theorem slots_eq (h : q.SameStorage u) : slots u.items u.cap = slots q.items q.cap := by
  have loc := congrArg (List.map (fun r => (⟨r,0⟩ : Addr))) h.roots
  have same : u.items.map Item.loc = q.items.map Item.loc := by
    simp only [List.map_map] at loc
    exact loc
  have len : u.items.length = q.items.length := h.size
  simp [slots,same,len,h.cap]

theorem sep (h : q.SameStorage u) (ok : separated q.items) : separated u.items := by
  let rel (x y : Nat) := ∀ j, x ≤ j ∧ j ≤ x+2 → ¬(y ≤ j ∧ j ≤ y+2)
  have pair : (q.items.map Item.root).Pairwise rel := List.pairwise_map.mpr ok
  rw [← h.roots] at pair
  exact List.pairwise_map.mp pair

theorem inside_eq (h : q.SameStorage u) : inside u.items = inside q.items := by
  let rel (xs : List Nat) (j : Nat) := ∃ r ∈ xs, r ≤ j ∧ j ≤ r+2
  have spec (xs : List Item) : inside xs = rel (xs.map Item.root) := by
    funext k
    apply propext
    constructor
    · rintro ⟨x,hx,atX⟩
      exact ⟨x.root,List.mem_map.mpr ⟨x,hx,rfl⟩,atX⟩
    · rintro ⟨r,hr,atR⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact ⟨x,hx,atR⟩
  rw [spec,spec,h.roots]

theorem dynamic (h : q.SameStorage u) : u.dynamic = q.dynamic := by
  funext j
  simp only [State.dynamic,h.cap,h.table,h.inside_eq]

theorem owns (h : q.SameStorage u) (s : Site) : u.owns s = q.owns s := by
  funext j
  simp only [State.owns,h.dynamic]

theorem touches (h : q.SameStorage u) (s : Site) : u.touches s = q.touches s := by
  funext j
  simp only [State.touches,h.plan,h.owns]

theorem events (h : q.SameStorage u) : releases u.items = releases q.items := by
  have eq := congrArg (List.map (fun r => Item.entry ⟨r,0⟩)) h.roots
  have entries : u.items.map Item.entry = q.items.map Item.entry := by
    simp only [List.map_map] at eq
    exact eq
  simp only [releases,List.map_reverse,entries]

theorem counts (h : q.SameStorage u) (b : Budget) : counted b u.items = counted b q.items := by
  have eq := congrArg (fun xs : List Nat => xs.reverse.foldl (fun b _ => Budget.record b) b) h.roots
  simpa [counted,← List.map_reverse,List.foldl_map] using eq

end SameStorage
end State
end Theseus.Library.Mini
