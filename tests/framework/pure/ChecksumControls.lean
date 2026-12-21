import tests.framework.pure.ChecksumCertificate

/-! Countermodels for weakened row sets. The first six controls concern
the implication checker, not the reachability of the countermodels.
The final control checks overflow on the selected recurrence itself. -/
namespace Theseus.Tests.ChecksumCertificate.Controls
open Framework Framework.Pure Framework.Recurrence Logic

private theorem rejects {v : Pure.Env} {Γ : List Affine} {goal : Affine}
    (ctx : Pure.Valid v Γ) (bad : ¬goal.Holds v) (t : Linear) :
    Linear.check Γ goal t = false :=
  Bool.eq_false_iff.mpr fun ok => bad (Linear.replay ctx ok)

theorem noCounterLo (t : Linear) : Linear.check (rows.eraseIdx 0) countLo t = false := by
  apply rejects (v := ⟨-2147483650,0,0⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem noCounterHi (t : Linear) : Linear.check (rows.eraseIdx 1) countHi t = false := by
  apply rejects (v := ⟨2147483647,0,0⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem noProductLo (t : Linear) : Linear.check (rows.eraseIdx 2) totalLo t = false := by
  apply rejects (v := ⟨0,-2147483650,-4294967300⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem noProductHi (t : Linear) : Linear.check (rows.eraseIdx 3) totalHi t = false := by
  apply rejects (v := ⟨0,2147483647,4294967294⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem noRelationLo (t : Linear) : Linear.check (rows.eraseIdx 4) totalLo t = false := by
  apply rejects (v := ⟨0,-2147483650,0⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem noRelationHi (t : Linear) : Linear.check (rows.eraseIdx 5) totalHi t = false := by
  apply rejects (v := ⟨0,2147483647,0⟩)
  · simp [Pure.Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

/-- A derivation for y+x has the wrong constant for y+(x+1). -/
theorem staleCounter :
    let old := Linear.add (.add (.mul 2 (.cite 1)) (.add (.cite 3) (.cite 5))) (.slack 65536)
    Linear.check rows ⟨-2,-2,0,2*2147483647⟩ old = true ∧
    Linear.check rows totalHi old = false := by
  decide

theorem overflow :
    let u := change.pair.run zero 65535
    u = ⟨65535,2147450880⟩ ∧ Fits u.y ∧ Fits (u.x+1) ∧
    ¬ change.pair.Safe u ∧
    integerOp .int "+" u.y (u.x+1) = .error (.ub "signed integer overflow") := by
  have last : change.pair.run zero 65535 = ⟨65535,2147450880⟩ :=
    change.pair.unique (change.pair.closed _ _) ⟨rfl,rfl⟩
  rw [last]
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · unfold Fits
    decide
  · unfold Fits
    decide
  · intro ok
    have bad : Fits 2147516416 := ok.total
    unfold Fits at bad
    omega

end Theseus.Tests.ChecksumCertificate.Controls
