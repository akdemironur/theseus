import OwnerComplete

/-! Explicit realization at each executable. Keep the header link and
    self-transfer guarantee. Recheck every private input to the method
    rules on the target, then use the original constructor paths. -/
noncomputable section
namespace Owner.Baseline
open Theseus Framework Library Client Provider OwnerDestroy OwnerReset

structure Realization (p : Program) where
  link : Header.Linked Pair.b p
  send : Move.Bound Move.localIds p
  read : Reads p Move.localIds
  resetSource : Source.Selected p Source.rest
  release : dropB.In p 0 1

def transfer : Realization Pair.clientTransferB where
  link := by constructor <;> first | rfl | decide
  send := ⟨by decide,rfl,rfl,rfl⟩
  read := rfl
  resetSource := ⟨Pair.clientTransferB_declarations,
    cpp_select% (select Pair.clientTransferB_declarations (.method "OwnerCell" "reset")
      (some "void (int *) noexcept")),
    cpp_select% (select Pair.clientTransferB_declarations (.constructor "OwnerCell")
      (some "void (int *) noexcept")),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  release := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

def recover : Realization Pair.clientRecoverB where
  link := by constructor <;> first | rfl | decide
  send := ⟨by decide,rfl,rfl,rfl⟩
  read := rfl
  resetSource := ⟨Pair.clientRecoverB_declarations,
    cpp_select% (select Pair.clientRecoverB_declarations (.method "OwnerCell" "reset")
      (some "void (int *) noexcept")),
    cpp_select% (select Pair.clientRecoverB_declarations (.constructor "OwnerCell")
      (some "void (int *) noexcept")),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  release := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

theorem realize {p : Program} (r : Realization p) :
    Header.Linked Pair.b p ∧ Self p names.transfer concrete ∧ Use p names concrete :=
  ⟨r.link,Move.selfRule r.send,
    ⟨⟨Native.laws _,Move.transferRule r.send,getRule r.read⟩,Install.active,
      resetIn r.resetSource r.release,destroyIn r.release⟩⟩

theorem transferOps : Use Pair.clientTransferB names concrete := (realize transfer).2.2
theorem recoverOps : Use Pair.clientRecoverB names concrete := (realize recover).2.2

open Install

theorem transferred : Complete Pair.clientTransferB 12 15 (disposed names src dst) :=
  Client.transferMain transferOps Native.plan rfl singleStart (by change 10+5 ≤ 2^31; decide)

theorem recovered : Complete Pair.clientRecoverB 18 26
    (Recovery.event names both ++ disposed names src occupied) := by
  have startup := bothStart
  rw [Install.source] at startup
  exact Recovery.run recoverOps script legal startup (by decide) (by change 11+15 ≤ 2^31; decide)

#print axioms realize
#print axioms transferOps
#print axioms recoverOps
#print axioms transferred
#print axioms recovered
end Owner.Baseline
