import Theseus.RunTrace

namespace PublicCalls.Witness
open Theseus Theseus.RollbackTrace

def result : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

theorem extract {x : Option (List Event × Outcome)} {n : Int} {w : List Event}
    (h : result x = some (w,n)) : x = some (w,.normal n) := by
  match x with
  | some (_, .normal _) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

#print axioms extract
end PublicCalls.Witness
