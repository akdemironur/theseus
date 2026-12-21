import OldGetter
import MaintenanceClient

/-! Link the same two-observation client to each accepted current method.
A read does not establish that a future destructor releases the target. -/
noncomputable section
namespace History
open Theseus Theseus.Framework Theseus.Library Observers Maintenance

def ClientA (p : Program) (key : String) : Prop :=
  ∀ s n, Accumulator.Bound n → Twice p key s.loc (.num n)
    (fun γ => Accumulator.own γ s n) (fun m => Accumulator.Supports m s)

def ClientB (p : Program) (key : String) : Prop :=
  ∀ (s : Unique.Site) (h : Unique.Holding), Twice p key s.loc (Unique.ptr (Unique.targetOf h))
    (fun γ => Logic.tickets γ (OwnerDestroy.resources s h))
    (fun m => OwnerDestroy.Supports m s (Unique.targetOf h))

theorem installA {p : Program} {d : Definition p} {f : Framework.Member p}
    (sel : Selected a d f) : ClientA p d.key := by
  intro s n bounded
  apply twice
  intro m live γ i k vs
  exact Store.carryA d f sel m s n live bounded γ i [0] _ vs k rfl

theorem installB {p : Program} {key : String} (rule : GoalB p key) : ClientB p key := by
  intro s h
  apply twice
  intro m live γ i k vs
  exact rule m s h live γ i [0] _ vs k rfl

#print axioms installA
#print axioms installB
end History
