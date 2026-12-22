import EraseFold
import Theseus.Framework.Physical

/-! The index list is newest first. Both its net data projection and its
live-slot interpretation process the tail first. The two loop parameters
are private and are charged by Buffer.implement, separately from data. -/
namespace Theseus.Tests.InferWipe.Layout
open Framework Framework.Physical Buffer Logic Logic.Indexed

def latest (n : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => (n-(t+1)) :: latest n t

def indices (n j : Nat) := latest n (n-j)

theorem next {n j : Nat} (bound : j+1 ≤ n) :
    indices n j = j :: indices n (j+1) := by
  unfold indices
  rw [show n-j = (n-(j+1))+1 by omega,latest]
  rw [show n-((n-(j+1))+1) = j by omega]

def applyWrites (xs : List Int) : List Nat → List Int
  | [] => xs
  | i::js => (applyWrites xs js).set i 0

theorem width (xs : List Int) (js : List Nat) :
    (applyWrites xs js).length = xs.length := by
  induction js with
  | nil => rfl
  | cons i js ih => rw [applyWrites,List.length_set,ih]

def data (xs : List Int) (j : Nat) := applyWrites xs (indices xs.length j)

theorem start (xs : List Int) : data xs xs.length = xs := by
  simp [data,indices,latest,applyWrites]

theorem advanceData (xs : List Int) (j : Nat) (less : j+1 ≤ xs.length) :
    (data xs (j+1)).set j 0 = data xs j := by
  unfold data
  rw [next less,applyWrites]

/-- Reuse only the final mathematical interpretation of a zero-filled
suffix. The actual VC invariant runs the schedule. -/
theorem result (xs : List Int) (j : Nat) (bound : j ≤ xs.length) :
    data xs j = (Invoke.suffix 0).image xs j := by
  by_cases last : j = xs.length
  · subst j
    rw [start,(Invoke.suffix 0).start]
  · have le : j+1 ≤ xs.length := by omega
    rw [← advanceData xs j le,result xs (j+1) le]
    exact (Invoke.suffix 0).step xs j le
termination_by xs.length-j
decreasing_by omega

def model : Invoke.Countdown where
  image := data
  point _ _ := 0
  result xs := List.replicate xs.length 0
  start := start
  width xs j := width xs (indices xs.length j)
  step := advanceData
  finish xs := (result xs 0 (Nat.zero_le _)).trans ((Invoke.suffix 0).finish xs)

def ops (c : Input) : List Nat → List Atom
  | [] => [.spend 0]
  | i::js => ops c js ++ [.write (advance c.base i) c.gen]

theorem storeAt {c : Input} {m : Memory} {xs : List Int} {i : Nat}
    (valid : Values c m xs) (bound : i < xs.length) :
    ∃ out, Edits m out [.write (advance c.base i) c.gen] ∧ Values c out (xs.set i 0) := by
  obtain ⟨b,atI⟩ := valid i xs[i] (List.getElem?_eq_getElem bound)
  refine ⟨_,Edits.write (w := .num 0) atI trivial,?_⟩
  intro j x hx
  by_cases same : i = j
  · subst j
    rw [List.getElem?_set_self bound] at hx
    cases Option.some.inj hx
    exact ⟨_,atI.after (w := .num 0) trivial⟩
  · rw [List.getElem?_set_ne (by omega)] at hx
    obtain ⟨_,atJ⟩ := valid j x hx
    refine atI.frame atJ ?_ (.num 0)
    intro h
    apply same
    have eq := congrArg Addr.index h
    simpa [advance] using eq

/-- The certificate uses the caller-visible input memory, at the actual
offset and generation. The same base may be a subrange of an allocation. -/
theorem execute {c : Input} {m : Memory} {xs : List Int} (valid : Values c m xs)
    (j : Nat) (bound : j ≤ xs.length) :
    ∃ out, Edits m out (ops c (indices xs.length j)) ∧ Values c out (data xs j) := by
  by_cases last : j = xs.length
  · subst j
    rw [start,indices,Nat.sub_self,latest,ops]
    exact ⟨m,Edits.spend m 0,valid⟩
  · have le : j+1 ≤ xs.length := by omega
    obtain ⟨mid,earlier,values⟩ := execute valid (j+1) le
    have available : j < (data xs (j+1)).length := by
      rw [data,width]
      exact le
    obtain ⟨out,one,after⟩ := storeAt values available
    rw [next le,ops,← advanceData xs j le]
    exact ⟨out,earlier.thenDo one,after⟩
termination_by xs.length-j
decreasing_by omega

theorem completed {c : Input} {m : Memory} {xs : List Int} (valid : Values c m xs) :
    ∃ out, Edits m out (ops c (indices xs.length 0)) ∧
      Values c out (List.replicate xs.length 0) ∧
      ∀ p : Physical.Projection, p.blocked (ops c (indices xs.length 0)) = false → p.Kept m out := by
  obtain ⟨out,edits,values⟩ := execute valid 0 (Nat.zero_le _)
  have all : data xs 0 = List.replicate xs.length 0 := model.finish xs
  rw [all] at values
  exact ⟨out,edits,values,edits.frame.protect⟩

theorem wrongOffset : indices 3 1 = [1,2] ∧
    applyWrites [8,9,4] (indices 3 1) ≠ applyWrites [8,9,4] [0,1] := by decide

theorem changedGeneration {c : Input} {m out : Memory} {xs : List Int}
    (valid : Values c m xs) (i : Nat) (bound : i < xs.length) :
    ¬ Edits m out [.write (advance c.base i) (c.gen+1)] := by
  intro proof
  obtain ⟨b,given⟩ := valid i xs[i] (List.getElem?_eq_getElem bound)
  obtain ⟨b',seen,gen⟩ := proof.support (a := advance c.base i) (g := c.gen+1)
    (.inr (by simp [writes]))
  have eq := Option.some.inj (Option.some.inj (seen.symm.trans given.present))
  rw [eq,given.gen] at gen
  omega

end Theseus.Tests.InferWipe.Layout
