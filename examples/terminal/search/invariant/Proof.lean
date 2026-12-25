import Model

namespace App
open Theseus.Induction

/-- Include every head satisfying the bounds, even if the C++ loop never visits it. -/
def heads (q : Input) : List (Input × Head) :=
  (List.range (q.data.length + 1)).flatMap fun i =>
    (List.range (i + 1)).map fun n => (q, ⟨i,n⟩)

def input : Input := ⟨[7,4,7], 7⟩
def probes := heads input

cpp_check_invariant boundsFail for scan with bounds on probes

def exitOnly : Inv := fun q w => bounds q w && (scan.guard q w || scan.post q w)

cpp_check_invariant exitOnlyFails for scan with exitOnly on probes

/-- Two reads force count = 1 on the actual path. Admitting count = 0
at the same index would force a wrong result on the very next step. -/
theorem distinguish (j : Inv) (laws : Valid scan j) :
    j input ⟨2,1⟩ = true ∧ j input ⟨2,0⟩ = false := by
  have ok : scan.allowed input := by decide
  have first : j input ⟨1,1⟩ :=
    laws.step _ _ ok (laws.entry _ ok) (by decide)
  exact ⟨laws.step _ _ ok first (by decide), exitOnlyFails.exclude j laws⟩

def prefixCount : Inv := fun q w =>
  bounds q w && decide (w.count = objective (q.data.take w.i) q.key)

cpp_check_invariant prefixFailure for scan with prefixCount on probes

theorem prefixLaws : Valid scan prefixCount := by
  constructor
  · intro q _
    simp [prefixCount, scan, bounds, objective]
  · intro q w _ ok enabled
    have lt : w.i < q.data.length := of_decide_eq_true enabled
    have hit : q.data[w.i]? = some q.data[w.i] := List.getElem?_eq_getElem lt
    have small : w.count ≤ w.i := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1).1
    have eq : w.count = (q.data.take w.i).count q.key :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
    simp only [prefixCount, bounds, scan, advance, objective, Bool.and_eq_true,
      decide_eq_true_eq, hit, Option.some.injEq, Theseus.Framework.Buffer.Scalar.countStep _ _ lt]
    split <;> omega
  · intro q w _ ok done
    have ge : ¬ w.i < q.data.length := of_decide_eq_false done
    simp [prefixCount, bounds] at ok
    have last : w.i = q.data.length := by omega
    simpa [last, scan] using ok.2

theorem result : Claim program := by
  refine viaInvariant prefixCount ?_ prefixLaws
  intro q w h
  exact (Bool.and_eq_true _ _ |>.mp h).1

end App
