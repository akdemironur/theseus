import MaintenanceClient
import ReceiptCount
import ReceiptReset

/-! One abstract caller, four concrete links. No provider body occurs
    in the statement of the application-independent caller theorem. -/
noncomputable section
namespace Maintenance
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Observers

theorem originalA : GoalA Pair.a Accumulator.getDef.key := by
  have sel : Selected a Accumulator.getDef Accumulator.valueDef :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

theorem originalB : GoalB Pair.b oldB.key := by
  have sel : Selected b oldB OwnerDestroy.ptrB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

def CallsA (p : Program) (name : String) : Prop :=
  ∀ site n, Accumulator.Bound n → Twice p name site.loc (.num n)
    (fun γ => Accumulator.own γ site n) (fun m => Accumulator.Supports m site)

def CallsB (p : Program) (name : String) : Prop :=
  ∀ (s : Unique.Site) (h : Unique.Holding), Twice p name s.loc (Unique.ptr (Unique.targetOf h))
    (fun γ => tickets γ (OwnerDestroy.resources s h))
    (fun m => OwnerDestroy.Supports m s (Unique.targetOf h))

theorem linksA : CallsA Pair.a Accumulator.getDef.key ∧ CallsA Pair.editA Pair.Edits.getA.key := by
  have link : ∀ {p name}, GoalA p name → CallsA p name := by
    intro p name proved site n bounded
    exact twice fun m h γ i k vs => proved m site n h bounded γ i [0] _ vs k rfl
  exact ⟨link originalA,link retainedA⟩

theorem linksB : CallsB Pair.b oldB.key ∧ CallsB Pair.editB Pair.Edits.getB.key := by
  have link : ∀ {p name}, GoalB p name → CallsB p name := by
    intro p name proved s h
    exact twice fun m ok γ i k vs => proved m s h ok γ i [0] _ vs k rfl
  exact ⟨link originalB,link retainedB⟩
/-- An unchanged method key can mask a different return statement, or a
    newly ambiguous binding. Both defeat fresh observer selection. -/
theorem rejectA :
    let fn := {Pair.Edits.getA.fn with body := Stmt.skip}
    let p := {Pair.editA with funcs := Pair.editA.funcs.set 2 fn}
    ∀ (d : Framework.Definition p) (f : Framework.Member p), ¬ Selected a d f :=
  fun _ _ selected => Observers.stale.2 selected.binding

theorem rejectB :
    let p := {Pair.editB with funcs := Pair.editB.funcs ++ [Pair.Edits.getB.fn]}
    ∀ (d : Framework.Definition p) (f : Framework.Member p), ¬ Selected b d f :=
  fun _ _ selected => Observers.duplicate.2 selected.binding

end Maintenance
end
