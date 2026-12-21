import ReplacementMain
import Theseus.Applications.Owner
import Theseus.Library.Unique.ClientEntry

namespace Theseus.Tests.Replacement
open Logic Library.Unique

theorem checked : Checked programB 10 20 22 :=
  client (Applications.Owner.implementation linkB) entryB
    (by unfold Fits; decide) (by unfold Fits; decide) (by unfold Fits; decide)

theorem linked : Receipt programB 20 word 42 := checked.receipt

theorem complete : Framework.Automatic.Complete programB 20 := linked.complete

theorem verified : VerifiedMain programB (· = 20) (fun _ => False) := complete.verified

theorem allPaths {v : Word} {o : Outcome}
    (path : RollbackTrace.Walk programB .all (initial programB) v (.final o)) :
    o = .normal 20 ∧
    v = [.entered ⟨⟨24,0⟩,0,dtorName⟩,.entered ⟨⟨4,0⟩,0,dtorName⟩,
      .entered ⟨⟨1,0⟩,0,dtorName⟩] ∧ ∃ mid, report 10 20 22 mid :=
  checked.observation path

/-- At the actual return cut every padded slot is an in-bounds tombstone.
    This is stronger than the value and event projection at final states. -/
theorem holes (γ : Iris.GName) (Q : Logic.Post)
    (finish : ∀ m : Memory, m.scopes = [{}] → m.blocks.size = 42 →
      (∀ j : Nat, j < 42 → m.blocks[j]? = some none) →
      iprop(Indexed.heap γ m ⊢ wp programB
        (.live (.jump .ret :: Framework.Automatic.endCall) [.num 20] m) word Q)) :
    iprop(initialWorld γ (initial programB) ⊢ wp programB (initial programB) [] Q) := by
  apply linked
  intro m scope reclaimed size
  apply finish m scope size
  intro j lt
  have bound : j < m.blocks.size := by omega
  rw [Array.getElem?_eq_some_getElem _ _ bound]
  cases h : m.blocks[j] with
  | none => rfl
  | some block => exact (reclaimed j block (Array.getElem?_eq_some_iff.mpr ⟨bound,h⟩)).elim

#print axioms checked
#print axioms linked
#print axioms complete
#print axioms verified
#print axioms allPaths
#print axioms holes
end Theseus.Tests.Replacement
