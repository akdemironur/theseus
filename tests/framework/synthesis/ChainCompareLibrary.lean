import ChainCompareLaw

/-! The fixed lookup vocabulary cannot convert relink to a fold.
Account for the conversion separately from the public fold identities. -/
namespace Theseus.Tests.ChainCompare
open Logic Logic.Indexed Library.IntList ChainView AuxiliaryCases

def push (q : Addr × Batch) (x : Node) := (x.loc,shape.issue x q.1 ++ q.2)

theorem asFold (xs : List Node) (b : Addr) (ys : Batch) :
    relink shape b ys xs = (xs.foldl push (b,ys)).2 := by
  induction xs generalizing b ys with
  | nil => rfl
  | cons x xs ih => exact ih x.loc (shape.issue x b ++ ys)

theorem byLibrary : Law := by
  intro γ xs b
  fail_if_success cpp_aux_lookup
  let image (zs : List Node) := (shape.front zs b,shape.rows zs b)
  have fold := List.foldl_hom image (g₁ := fun zs x => x :: zs)
    (g₂ := push) (l := xs) (init := []) (fun _ _ => rfl)
  rw [List.foldl_flip_cons_eq_append',List.append_nil] at fold
  rw [asFold]
  exact congrArg (fun z => tickets γ z.2) fold

#print axioms asFold
#print axioms byLibrary
end Theseus.Tests.ChainCompare
