import Theseus.Logic.Normal

/-! Keep the full continuation theorem in each comparison. Existence
    comes only from a separately checked run on the same executable. -/
namespace Pair
open Theseus Logic RollbackTrace

structure Observed (p : Program) (cut : Prop) (z : Int) (events : Word) : Prop where
  complete : cut
  checked : VerifiedMain p (· = z) (fun _ => False)
  safe : NormalResult p z
  outcome : ∀ o, OutcomeOf p o ↔ o = .normal z
  history : ∀ w o, Walk p .all (initial p) w (.final o) ↔ w = events ∧ o = .normal z

theorem observe {p : Program} {cut : Prop} {z : Int} {events : Word}
    (run : cut) (checked : VerifiedMain p (· = z) (fun _ => False))
    (trace : ∀ {w o}, Walk p .all (initial p) w (.final o) → w = events ∧ o = .normal z)
    (witness : OutcomeOf p (.normal z)) : Observed p cut z events := by
  refine ⟨run,checked,checked.normal,fun _ => ⟨checked.only,fun eq => eq.symm ▸ witness⟩,?_⟩
  intro w o
  refine ⟨trace,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,run,final⟩ := witness
  cases final
  obtain ⟨events,path⟩ := observed run
  exact (trace path).1 ▸ path

#print axioms observe
end Pair
