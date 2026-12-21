import Theseus.Framework.Integral
import Theseus.Logic.Slice

/-! Pure projections and finite-map equalities at an indexed write. A hit
requires a live array index. A miss requires inequality of the actual cell
indices, even when the whole block is shared. No rule concludes a load,
ownership assertion or source transition from a projected equality. -/
namespace Theseus.Framework.Dispatch
open Logic.Indexed

theorem block (a : Addr) (i : Nat) : (advance a i).block = a.block := rfl
theorem index (a : Addr) (i : Nat) : (advance a i).index = a.index+i := rfl

theorem location {a b : Addr} (same : a.block = b.block) (atIndex : a.index = b.index) :
    Value.loc a = Value.loc b := by
  cases a
  cases b
  exact congrArg Value.loc (Addr.mk.injEq .. |>.mpr ⟨same,atIndex⟩)

theorem commit {m : Memory} {a : Addr} {b : Block} {v : Value} (live : a.block < m.blocks.size) :
    (put m a b v).blocks[a.block]? =
      some (some {b with cells := b.cells.insert a.index v}) :=
  Array.getElem?_setIfInBounds_self_of_lt live

theorem outside {m : Memory} {a : Addr} {b : Block} {v : Value} {j : Nat}
    (ne : a.block ≠ j) : (put m a b v).blocks[j]? = m.blocks[j]? :=
  Array.getElem?_setIfInBounds_ne ne

theorem readOwn {cells : Std.TreeMap Nat Value} {v d : Value} {i : Nat} :
    (cells.insert i v).getD i d = v := Std.TreeMap.getD_insert_self

theorem readOther {cells : Std.TreeMap Nat Value} {v d : Value} {i j : Nat} (ne : i ≠ j) :
    (cells.insert i v).getD j d = cells.getD j d := by
  rw [Std.TreeMap.getD_insert]
  simp only [Std.compare_eq_eq_iff_eq,ne,ite_false]

theorem offset {n h i : Nat} (_positive : 0 < n) :
    ((h+1)%n + i)%n = (h+(i+1))%n := by
  rw [Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1]

theorem oneTurn {n h i : Nat} (_positive : 0 < n) (bound : h+i < 2*n) :
    (h+i)%n = if h+i < n then h+i else h+i-n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

variable {α : Type} {node : α} {todo done : List α}

theorem turn : (node::todo).reverse ++ done = todo.reverse ++ node::done := by
  rw [List.reverse_cons,List.append_assoc]
  rfl

theorem permutation : (todo.reverse ++ node::done).Perm ((node::todo) ++ done) := by
  rw [← turn]
  exact List.Perm.append_right done (List.reverse_perm _)

/-- Slot sets use arbitrary physical ownership predicates, so payload
equality cannot identify two nodes. -/
def support (owns : α → Nat → Prop) (xs : List α) (j : Nat) := ∃ x ∈ xs, owns x j

def union (a b : Nat → Prop) (j : Nat) := a j ∨ b j
def disjoint (a b : Nat → Prop) := ∀ j, a j → ¬b j

variable {owns : α → Nat → Prop}

theorem supportCons {j : Nat} :
    support owns (node::todo) j ↔ owns node j ∨ support owns todo j := by
  simp only [support,List.mem_cons,or_and_right,exists_or,exists_eq_left]

/-- Only the two occurrence shapes of supportCons are instantiated. -/
theorem exchange :
    union (support owns (node::todo)) (support owns done) =
    union (support owns todo) (support owns (node::done)) := by
  funext j
  apply propext
  unfold union
  grind (instances := 8) (branches := 8) (gen := 2) only [= supportCons]

theorem independent (head : disjoint (owns node) (support owns todo))
    (prior : disjoint (support owns (node::todo)) (support owns done)) :
    disjoint (support owns todo) (support owns (node::done)) := by
  intro j tail moved
  rcases supportCons.mp moved with ownsHead | previous
  · exact head j ownsHead tail
  · exact prior j (supportCons.mpr (.inr tail)) previous

end Theseus.Framework.Dispatch
