import ChainCompareLaw
import AuxiliaryReverse
import AuxiliaryChecksum
import Theseus.Applications.ChainAPI

/-! Both caller proofs depend on the same ticket equality. The body of
each proof is fixed before importing any of the three implementations. -/
noncomputable section
namespace Theseus.Tests.ChainCompare
open Framework.Segments Logic Logic.Indexed Library Library.IntList ChainView
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {s : Site} {xs ys : List Node} {m : Memory} {a b : Addr}

def Operation := ∀ {p : Program}, Header.Linked library p → Applications.Nodes.Offers p .reverse
def Reverse := VerifiedMain program (· = 42) (fun _ => False)

/-- Convert the actual redirected tickets after the physical traversal. -/
theorem update (law : Law) (h : Ready m s xs) :
    heap γ m ∗ own γ s xs ⊢ |==> (heap γ (reversed m s xs) ∗ own γ s xs.reverse) := by
  have run := AuxiliaryReverse.accumulate (γ := γ) h.turn
  rw [List.append_nil,Shape.path,sep_emp.to_eq] at run
  have ordered : tickets γ (AuxiliaryReverse.batch xs []) =
      shape.segment γ (top xs.reverse) xs.reverse .null := by
    rw [closed,shape.tickets_eq]
    exact law γ xs .null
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

theorem realize (law : Law) : Operation := by
  intro p link γ m s xs k vs ordinary live _ room i order args given
  have extract : heap γ m ∗ (concrete.own γ s xs ∗ Action.reverse.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,C,-⟩
    iapply representation.ready live.1 $$ [$W $C]
  apply Rule.inspect extract
  intro h
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  apply Rule.lift (exit := .value .unit) (out := reversed m s xs)
    (Applications.Nodes.reversePath link h live.2.1 given (ordinary m _) (by omega))
  have transaction := update (γ := γ) law h
  rw [own_eq] at transaction
  dsimp only [post,concrete,Action.result,Action.next,Action.input,Action.output]
  iintro ⟨W,R,X⟩
  imod transaction $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.reverse.live (h.reverse_effect.dead 0 live.2.1),h.reverse_effect⟩

/-- Install the supplied reversal and select the other operations
individually. No complete IntList implementation is an argument. -/
theorem caller (op : Operation) : Reverse := by
  apply Client.verify entry (by decide) (by decide) (V := concrete)
  refine ⟨construct_spec linked,?_,destroy_spec linked⟩
  intro action
  cases action with
  | empty => exact Applications.Nodes.empty linked
  | push x => exact Applications.Nodes.push linked x
  | pop a g old => exact Applications.Nodes.pop linked a g old
  | reverse => exact op linked
  | clear => exact Applications.Nodes.clear linked

open AuxiliaryChecksum (piece splitResult)

theorem segment (law : Law) : piece γ a xs b = shape.segment γ a xs.reverse b := by
  rw [piece,Shape.segment,law,shape.tickets_eq]

theorem divide (law : Law) :
    piece γ a (xs ++ ys) b =
      iprop(⌜shape.clear ys.reverse b⌝ ∗ piece γ a ys (shape.front xs.reverse b) ∗
        piece γ (shape.front xs.reverse b) xs b) := by
  rw [segment law,segment law,segment law,List.reverse_append]
  apply BIBase.BiEntails.to_eq
  constructor
  · exact shape.split
  · iintro ⟨%clear,H⟩
    iapply shape.append clear $$ H

theorem restore (law : Law) :
    splitResult γ s xs ys = representation γ s (xs ++ ys).reverse := by
  let head := top (xs ++ ys).reverse
  have whole : piece γ head (xs ++ ys) .null = chain γ (xs ++ ys).reverse := by
    rw [segment law,ChainView.closed,chain_eq]
  rw [divide law,ChainView.first] at whole
  dsimp only [splitResult,representation]
  rw [← whole]
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro ⟨C,H⟩
    iframe C H
    ipureintro; exact .inl rfl
  · iintro ⟨C,-,H⟩
    iframe C H

def Checksum := ∀ {γ : GName} {s : Site} {xs ys : List Node} {m : Memory}
    {k : Code} {vs : Stack}, concrete.live m s (xs ++ ys) → (xs ++ ys).length ≤ 65535 →
    m.blocks.size + (3+(xs ++ ys).length) ≤ 2^31 → Object.Ordinary k →
    Invocation γ RecurrenceSource.program RecurrenceCases.checksumDecl.key [.loc s.field]
      m (representation γ s (xs ++ ys)) k vs (fun ex out ev => iprop(
        ⌜ex = .value (.num (RecurrenceChecksum.answer (xs ++ ys))) ∧ ev = [] ∧
          Changes m out (3+(xs ++ ys).length) (footprint s (xs ++ ys)) ∧
          concrete.live out s (xs ++ ys).reverse⌝ ∗ splitResult γ s xs ys))

theorem splitCall (law : Law) : Checksum := by
  intro γ s xs ys m k vs live bound room phase
  rw [restore law]
  exact InvariantList.invocation γ live bound room phase

#print axioms update
#print axioms realize
#print axioms caller
#print axioms segment
#print axioms divide
#print axioms restore
#print axioms splitCall
end Theseus.Tests.ChainCompare
