import DebitBody
import DebitGood
import DebitQuestions

namespace Debit
open Theseus Logic Framework.SpecCheck

theorem noWrongObservation : ¬Checks source exactly (.witness 5 2) := by
  intro bad
  have eq : (2 : Int) = 1 := bad.2.1
  contradiction

theorem noPromotion : Checks source weak (.permission 5 2) ∧ ¬source.Actual 5 2 := by
  refine ⟨tooWeak,fun path => ?_⟩
  have eq : (2 : Int) = 1 := fixed 5 2 five path
  contradiction

/-- Neither a search notice nor a survived input is a disproof. -/
theorem disjoint :
    (Test.survival (I := Int) (O := Int) 5 1).status ≠ .contractCounterexample ∧
    (Test.permission (I := Int) (O := Int) 5 2).status ≠ .executionWitness := by
  decide

theorem noSpuriousDefect : ¬Checks source exactly (.counterexample 5 1) := by
  intro bad
  exact refuted bad fixed

example : Checks source exactly (.witness 5 1) := by
  fail_if_success exact Notice.unknownEquivalence
  fail_if_success exact Notice.timeout
  fail_if_success exact tooWeak
  exact positive

/-- A probe which saw no edge contributes no negative theorem. -/
theorem noInference :
    probe source.program source.site false 0 (initial source.program) = false ∧
    source.Took false := ⟨rfl,tookElse⟩

/-- A false predicate satisfied the former premises, including the
    actual sibling. It cannot describe this imported comparison. -/
theorem noVacuousBranch :
    (∀ i, funded.pre i → ¬(fun _ : Int => False) i) ∧ funded.Legal 5 ∧ ¬(fun _ : Int => False) 5 ∧
    source.Took false ∧ source.Actual 5 1 ∧
    ¬Checks source funded (.unreachable true (fun _ => False) 5 1) := by
  refine ⟨fun _ _ => id,?_,id,tookElse,paid,?_⟩
  · cpp_spec [funded, exactly, Fits]
  · intro forged
    cases forged.2.2.2.2.2.1 with
    | lt n _ agree _ =>
      exact (agree (n-1)).mpr (by simp; omega)

theorem wrongDirection (pred : Int → Prop) :
    ¬Checks source funded (.unreachable false pred 5 1) := by
  intro wrong
  exact wrong.2.2.2.2.2.2 tookElse

theorem wrongStatement : ¬Guard {source with index := 1} true overdrawn 5 := by
  intro bad
  cases bad with
  | lt n h _ _ => contradiction

theorem wrongThreshold : ¬Guard source true (fun n => n < 3) 5 := by
  intro bad
  cases bad with
  | lt n h agree _ =>
    have eq : n = 4 := Option.some.inj (h.symm.trans rfl)
    subst n
    have := (agree 3).mpr (by decide)
    contradiction

/- The same reached states cannot establish a different formal value.
    No failure of this bounded witness is used as a negative theorem. -/
set_option maxRecDepth 8192 in
example : source.Reached false 5 := by
  fail_if_success
    have mismatched : source.Reached false 6 :=
      reachedSibling source false 6 120 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact atElse

theorem shortFuel : excludes program source.site true 1 1 (initial program) = false := by
  decide +kernel

theorem incomplete (p : Program) (st : State) (site : String) (n arity : Nat) (b : Bool)
    (large : max 1 arity < choiceArity p st) : excludes p site b arity (n+1) st = false := by
  simp [excludes,successors,Nat.not_le.mpr large]

theorem cannotExcludeLive (n arity : Nat) :
    excludes program source.site false arity n (initial program) ≠ true :=
  fun h => noEdge source false arity n h tookElse

end Debit
