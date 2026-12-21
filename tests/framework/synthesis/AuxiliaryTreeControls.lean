import AuxiliaryTree

namespace Theseus.Tests.AuxiliaryTreeControls
open Framework Framework.Tree AuxiliaryTree

/-- An ordinary explicit fallback is downstream of the discovery. -/
theorem manual (t : Shape) (k : Nat) (u : Shape) (j : Nat) :
    emitVisits t k (emitVisits u j []) = emitVisits t k [] ++ emitVisits u j [] := by
  suffices ∀ s x tail, emitVisits s x tail = emitVisits s x [] ++ tail by
    exact this t k _
  intro s x tail
  induction s generalizing x tail with
  | empty => rfl
  | fork l r il ir =>
    rw [emitVisits, emitVisits, ir, il, ir _ (emitVisits l _ []), List.cons_append, List.append_assoc]

/-- Failed trials must leave the stronger equality under congruence available.
One candidate does not generalize the physical offset. -/
theorem replay (t : Shape) (k : Nat) (rest : List Task) :
    (emitVisits t k (agenda rest)).length = (emitVisits t k [] ++ agenda rest).length := by
  fail_if_success cpp_aux_binary_limited 1 64
  fail_if_success cpp_aux_binary_limited 24 3
  fail_if_success cpp_aux_binary_replay 0
  fail_if_success cpp_aux_binary_replay 2
  cpp_aux_binary_replay 1

theorem wrongOrder :
    ¬ ∀ (t : Shape) (k : Nat) (u : Shape) (j : Nat),
      emitVisits t k (emitVisits u j []) = emitVisits u j [] ++ emitVisits t k [] := by
  fail_if_success
    have wrong (t : Shape) (k : Nat) (u : Shape) (j : Nat) :
        emitVisits t k (emitVisits u j []) = emitVisits u j [] ++ emitVisits t k [] := by
      cpp_aux_binary
  intro h
  have bad := congrArg (List.map Task.offset) (h .empty 0 .empty 1)
  exact (by decide : ([0,1] : List Nat) ≠ [1,0]) bad

/-- The true law below needs two instantiations on the same child.
The proposed binary grammar must defer it to the explicit fallback. -/
def duplicated (t : Shape) (tail : List Nat) : List Nat :=
  match t with
  | .empty => 0 :: tail
  | .fork l _ => duplicated l (duplicated l tail)

theorem noSiblingReuse (t u : Shape) :
    duplicated t (duplicated u []) = duplicated t [] ++ duplicated u [] := by
  fail_if_success cpp_aux_binary
  fail_if_success cpp_aux_binary_replay 0
  suffices ∀ s tail, duplicated s tail = duplicated s [] ++ tail by exact this t _
  intro s tail
  induction s generalizing tail with
  | empty => rfl
  | fork l r ih _ =>
    rw [duplicated, duplicated, ih, ih tail, ih (duplicated l []), List.append_assoc]

/-- A different type, argument order and stable parameter.
The larger generalization should succeed but remain unused. -/
inductive Pairing where
  | unit
  | pair (l r : Pairing)

def mark (tag : Nat) (xs : List Nat) (t : Pairing) : List Nat :=
  match t with
  | .unit => tag :: xs
  | .pair l r => mark tag (mark tag xs r) l

theorem stable (tag : Nat) (t u : Pairing) :
    mark tag (mark tag [] u) t = mark tag [] t ++ mark tag [] u := by
  cpp_aux_binary

theorem reuse (xs : List Nat) (x : Nat) :
    (x :: xs).reverse = xs.reverse ++ [x] := by
  cpp_aux_binary

#print axioms manual
#print axioms replay
#print axioms wrongOrder
#print axioms noSiblingReuse
#print axioms stable
#print axioms reuse
end Theseus.Tests.AuxiliaryTreeControls
