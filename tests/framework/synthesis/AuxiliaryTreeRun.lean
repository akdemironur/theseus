import AuxiliaryTree
import TreeBody
import TreeCaller

/-! Use the same selected implementation and open caller with a
separate ranking proof. No prior closed link is imported. -/
namespace Theseus.Tests.AuxiliaryTree
open TreeInput Framework Logic

theorem implementation {p : Program} (link : Header.Linked library p) :
    Tree.Spec p TreeBody.selected.key := TreeBody.implementWith metric link

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = 3) (fun _ => False) :=
  TreeCaller.caller rfl (implementation linked)

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 3 :=
  verified.only path

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal n) => n = 3
    | .final (.terminated _) | .final (.fault _) => False := by
  have result := adequacy verified s path
  cases s with
  | live => exact result
  | final o => cases o <;> exact result

#print axioms implementation
#print axioms linked
#print axioms verified
#print axioms only
#print axioms safe
end Theseus.Tests.AuxiliaryTree
