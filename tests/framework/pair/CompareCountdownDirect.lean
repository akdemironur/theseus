import EqualProvider

/-! Direct specialization to the bounded public value. Reason separately
    at full capacity and at an allowed write. No private rule record. -/
noncomputable section
namespace Accumulator.Comparison
open Theseus Logic Logic.Indexed Framework Library Iris Iris.BI
local bi (IProp CppGF)

theorem direct {p : Program} (link : Header.Linked Pair.equalA p) :
    Spec p Equal.advance.key Equal.get.key Equal.view := by
  constructor
  · intro γ m s n i k vs live bound ok room
    change Supports m s at live
    dsimp only [Equal.view,concrete]
    apply Rule.inspect live.read
    intro h
    have range : Bound (Equal.remaining n) := by
      unfold Bound Equal.remaining at *
      omega
    have act := Equal.run link h range i k vs [0] (.ptr s.loc :: vs) rfl ok room
    have update := Equal.update γ h
    by_cases limit : n = 10
    · subst n
      rw [show Equal.done m s (Equal.remaining 10) = Method.padded m 1 from rfl,
        show Equal.spend (Equal.remaining 10) = Equal.remaining (next 10) from rfl] at update
      refine Rule.lift (exit := .value (.num 0)) (out := Method.padded m 1) act ?_
      dsimp only [result,Equal.view,concrete]
      iintro A
      imod update $$ A with ⟨W,X⟩
      imodintro
      iframe W X
      ipureintro
      have unchanged := Changes.holes m 1 (fun _ => False)
      exact ⟨rfl,rfl,next_bound bound,live.preserve unchanged id,
        unchanged.widen (fun _ bad => bad.elim)⟩
    · have fresh : Equal.remaining n ≠ 0 := by unfold Equal.remaining; omega
      have debit : Equal.spend (Equal.remaining n) = Equal.remaining (next n) := by
        simp only [Equal.spend,next,limit,↓reduceIte,Equal.remaining]
        omega
      have reply : Equal.answer (Equal.remaining n) = response n := by
        simp only [Equal.answer,response,limit,fresh,↓reduceIte]
      rw [reply] at act
      rw [debit] at update
      refine Rule.lift (exit := .value (response n))
        (out := Equal.done m s (Equal.remaining n)) act ?_
      dsimp only [result,Equal.view,concrete]
      iintro A
      imod update $$ A with ⟨W,X⟩
      imodintro
      iframe W X
      ipureintro
      have write : Changes m (Equal.done m s (Equal.remaining n)) 1
          (fun j => n ≠ 10 ∧ j = s.member) := by
        rw [Equal.done,ite_eq_right fresh]
        exact (Changes.write (W := fun j => n ≠ 10 ∧ j = s.member)
          h.slot (.num _) ⟨limit,rfl⟩).trans (Changes.holes _ _ _)
      exact ⟨rfl,rfl,next_bound bound,
        live.preserve write (fun bad => Nat.ne_of_lt live.before bad.2),write⟩
  · intro γ m s n i k vs live bound ok room
    change Supports m s at live
    dsimp only [Equal.view,concrete]
    apply Rule.inspect live.read
    intro h
    have act := Equal.observe link h (by unfold Bound Equal.remaining at *; omega)
      i k vs [0] (.ptr s.loc :: vs) rfl ok room
    rw [show 10 - Equal.remaining n = n by unfold Equal.remaining; omega] at act
    refine Rule.lift (exit := .value (.num n)) (out := Method.padded m 1) act ?_
    dsimp only [result,Equal.view,concrete]
    have keep : heap γ m ⊢ heap γ (Method.padded m 1) :=
      heap.transport (fun _ _ hb =>
        (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) h.direct.runtime
    iintro ⟨W,X⟩
    imodintro
    ihave W := keep $$ W
    iframe W X
    ipureintro
    have same := Changes.holes m 1 (fun _ => False)
    exact ⟨rfl,rfl,bound,live.preserve same id,same⟩

#print axioms direct
end Accumulator.Comparison
