import Theseus.Repairability.Checker
import Theseus.KernelEq

namespace Theseus.Repairability

/-- A disjoint packing gives a lower bound on the number of bad inputs.
    The path and decision key never occur in the statement. -/
structure PairPath where
  key : Key
  lhs : List Nat
  lhsTail : List Nat
  rhs : List Nat
  rhsTail : List Nat

abbrev Row := List Int × Int
abbrev Pair := Row × Row

def outcomes (p : Program) (names : List String) (view : Lens) (arity : Nat)
    (entry : Row → State × Int) (x : Pair × PairPath) (n : Int) :=
  let rows := [entry x.1.1,entry x.1.2]
  let w := x.2
  (evaluate p names rows view arity 0 w.lhs w.lhsTail w.key (n,[]),
   evaluate p names rows view arity 1 w.rhs w.rhsTail w.key (n,[]))

theorem pairs_sound {p : Program} {names : List String} {view : Lens} {entry : Row → State × Int}
    (arity : Nat) (paths : List (Pair × PairPath)) {pairs : List Pair}
    (ids : paths.map Prod.fst = pairs)
    (different : pairs.all (fun x => x.1.2 != x.2.2) = true)
    (checked : ∀ n : Int, paths.map (fun x => outcomes p names view arity entry x n) =
      paths.map (fun x => (some (.normal n,x.1.1.2), some (.normal n,x.1.2.2)))) :
    ∀ x ∈ pairs, Impossible p names [entry x.1,entry x.2] view (fun a => a.2 = []) := by
  intro x hx
  have ne := List.all_eq_true.mp different x hx
  rw [← ids] at hx
  obtain ⟨⟨_,w⟩,mem,rfl⟩ := List.mem_map.mp hx
  apply ruleOut
  intro d
  have eq := fun n => List.map_eq_map_iff.mp (checked n) _ mem
  have l := direct (arity := arity) d 0 w.lhs w.lhsTail w.key
    (fun n => congrArg Prod.fst (eq n))
  have r := direct (arity := arity) d 1 w.rhs w.rhsTail w.key
    (fun n => congrArg Prod.snd (eq n))
  exact (bne_iff_ne.mp ne) (l.symm.trans r)

end Theseus.Repairability
