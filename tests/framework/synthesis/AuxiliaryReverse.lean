import AuxiliaryCases

/-! The physical rule accumulates the actual next-cell tickets. Only
after the final store do we convert that ordered batch to the public
chain, using the generated equality. -/
noncomputable section
namespace Theseus.Tests.AuxiliaryReverse
open Framework.Segments Logic Logic.Indexed Library Library.IntList ChainView AuxiliaryCases
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {s : Site} {xs ys : List Node} {m : Memory} {p : Program}

def batch (xs ys : List Node) :=
  relink shape (top ys) (shape.rows ys .null) xs

theorem next (x : Node) (xs ys : List Node) :
    batch (x::xs) ys = batch xs (x::ys) := by
  rw [batch,batch,relink,Shape.rows,ChainView.first]
  rfl

theorem accumulate (h : Turn m s xs ys) :
    heap γ m ∗ own γ s xs ∗ shape.path γ ys .null ⊢ |==>
      (heap γ (stitch m s xs ys) ∗ tickets γ (container s (top (xs.reverse ++ ys))) ∗
        tickets γ (batch xs ys)) := by
  induction xs generalizing ys m with
  | nil =>
    have last := ChainView.finish (γ := γ) h
    rw [own,closed,shape.tickets_eq] at last
    simpa only [own,closed,shape.tickets_eq,List.reverse_nil,List.nil_append,stitch,batch,relink]
      using last
  | cons n xs ih =>
    rw [stitch,reverse_progress,next]
    iintro H
    imod turn h $$ H with H
    iapply ih h.step $$ H

theorem update (h : Ready m s xs) :
    heap γ m ∗ own γ s xs ⊢ |==> (heap γ (reversed m s xs) ∗ own γ s xs.reverse) := by
  have run := accumulate (γ := γ) h.turn
  rw [List.append_nil,Shape.path,sep_emp.to_eq] at run
  have ordered : tickets γ (batch xs []) = shape.segment γ (top xs.reverse) xs.reverse .null := by
    rw [closed,shape.tickets_eq]
    exact generated γ xs
  rw [ordered] at run
  have pad : heap γ (stitch m s xs []) ⊢ heap γ (reversed m s xs) :=
    heap.transport (fun _ _ mem =>
      (Object.holes_at (Array.getElem?_eq_some_iff.mp mem).choose _).trans mem) h.reverse.runtime
  iintro H
  imod run $$ H with ⟨W,C,R⟩
  imodintro
  unfold own
  iframe C R
  iapply pad $$ W

/-- Reuse the original all-choice path and public contract. The
spatial transaction uses the individual link updates above. -/
theorem operation (link : Header.Linked library p) : Applications.Nodes.Offers p .reverse := by
  intro γ m s xs k vs ordinary live _ room i order args given
  have extract : heap γ m ∗ (concrete.own γ s xs ∗ Action.reverse.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,C,-⟩
    iapply representation.ready live.1 $$ [$W $C]
  apply Rule.inspect extract
  intro h
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  apply Rule.lift (exit := .value .unit) (out := reversed m s xs)
    (Applications.Nodes.reversePath link h live.2.1 given (ordinary m _) (by omega))
  have transaction := update (γ := γ) h
  rw [own_eq] at transaction
  dsimp only [post,concrete,Action.result,Action.next,Action.input,Action.output]
  iintro ⟨W,R,X⟩
  imod transaction $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.reverse.live (h.reverse_effect.dead 0 live.2.1),h.reverse_effect⟩

theorem client : VerifiedMain program (· = 42) (fun _ => False) := by
  apply Client.verify entry (by decide) (by decide) (V := concrete)
  have other := implementation linked
  refine ⟨other.construct,?_,other.destroy⟩
  intro op
  cases op with
  | reverse => exact operation linked
  | _ => exact other.invoke _

#print axioms client
end Theseus.Tests.AuxiliaryReverse
