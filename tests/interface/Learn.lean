import Theseus.Interface.Learn

namespace LearnTest
open Theseus.Induction

def corners : Problem Bool (Nat × Nat) where
  allowed := id
  start _ := (0,2)
  guard _ _ := false
  next _ s := s
  post _ s := s == (0,2)

def allHeads : Candidate Bool (Nat × Nat) := fun _ _ => true
def fields : List (Measure Bool (Nat × Nat)) :=
  [⟨"a",fun _ s => s.1⟩, ⟨"b",fun _ s => s.2⟩, ⟨"ignored",fun _ _ => 0⟩, ⟨"ignored",fun _ _ => 2⟩]

def probes := (false,(0,0)) :: (List.range 3).flatMap fun a =>
  (List.range 3).map fun b => (true,(a,b))

cpp_learn_invariant corner for corners requiring allHeads from fields on probes limit 100
example : Learn.RulesOut corners allHeads fields 2 := corner.lower
-- The labels of both constants are identical. Their meanings differ.
example (x s) : corner x s ↔ allHeads x s ∧ s.1 = 0 ∧ s.2 = 2 := corner.spec x s
example (x s) (h : corner x s) : allHeads x s := corner.safe _ _ h
example : find? corners corner probes = none := by decide
cpp_learn_invariant small for corners requiring allHeads from fields on probes limit 1 with_sums
def empty : List (Measure Bool (Nat × Nat)) := []
cpp_learn_invariant noneFit for corners requiring allHeads from empty on probes limit 100 with_sums
example : Learn.NoConjunction corners allHeads empty := noneFit.impossible
example : Learn.NoConjunction corners allHeads (withSums empty) := noneFit.sumsImpossible
def bad : Candidate Bool (Nat × Nat) := fun _ _ => false
cpp_learn_invariant rejectsEntry for corners requiring bad from fields on probes limit 100 with_sums
example : Learn.NoConjunction corners bad fields := rejectsEntry.impossible
def emptyRows : List (Bool × Nat × Nat) := []
cpp_learn_invariant noEvidence for corners requiring allHeads from fields on emptyRows limit 100
def sufficient : Candidate Bool (Nat × Nat) := fun _ p => p == (0,2)
cpp_learn_invariant zeroTerms for corners requiring sufficient from fields on probes limit 5
example (x s) : zeroTerms x s ↔ sufficient x s := zeroTerms.spec x s
run_cmd do
  for n in [`LearnTest.small, `LearnTest.noneFit, `LearnTest.rejectsEntry, `LearnTest.noEvidence,
            `LearnTest.small.sumsImpossible, `LearnTest.rejectsEntry.sumsImpossible] do
    if (← Lean.getEnv).contains n then throwError "unexpected proposal {n}"

-- Generate independent graphs for the same vocabulary, including cycles.
-- Brute force uses the original laws and no packed columns.
def recipe (start code : Nat) : Problem Bool Nat where
  allowed := id
  start _ := start
  guard _ s := decide (code / 5^s % 5 < 3)
  next _ s := code / 5^s % 5
  post _ s := code / 5^s % 5 == 3

set_option maxHeartbeats 10000000 in
run_cmd do
  let ms : List (Measure Bool Nat) :=
    [⟨"s",fun _ s => s⟩, ⟨"one",fun _ _ => 1⟩, ⟨"two",fun _ _ => 2⟩]
  let rows := [(true,0),(false,1),(true,1),(true,2)]
  let base := fun (_ : Bool) (_ : Nat) => true
  -- On three heads, a nonempty conjunction's truth set containing
  -- entry can require at most two exclusions.
  let options := Learn.shorter (Learn.language ms.length) 3
  for start in [:3] do
    for code in [:125] do
      let p := recipe start code
      let table := Learn.tabulate p base ms rows
      let result := Learn.solve table 100
      let trained := Learn.discover p base ms rows 100
      unless trained.result.status == result.status && trained.result.parts.length == result.parts.length do
        throwError "demand-driven search changed result at {start}/{code}"
      for (i,phase,parts) in trained.counterexamples do
        let (x,s) := rows[i]!
        unless failure p (Learn.strengthen base ms parts) x s == some phase do
          throwError "spurious refinement at {start}/{code}"
      if trained.result.status == "candidate" then
        let inv := Learn.strengthen base ms trained.result.parts
        unless (find? p inv rows).isNone do throwError "overfit proposal at {start}/{code}"
      let prior := Learn.explore table 100
      unless result.status == prior.status && result.parts.length == prior.parts.length do
        throwError "pruning changed result at {start}/{code}"
      let mut best := 3
      for terms in options do
        if terms.length < best && (find? p (Learn.strengthen base ms terms) rows).isNone then
          best := terms.length
      if result.status == "candidate" then
        let inv := Learn.strengthen base ms result.parts
        unless best == result.parts.length && (find? p inv rows).isNone do
          throwError "incorrect proposal at {start}/{code}"
      else
        unless best == 3 && result.status == "no_candidate" do
          throwError "missed proposal at {start}/{code}"
        let some trace := Learn.explain? p base ms rows | throwError "missing explanation"
        let selected := trace.toList.map fun (i,_,_) => rows[i]!
        unless Learn.obstruction p base ms (Learn.language ms.length) selected do
          throwError "invalid obstruction at {start}/{code}"

end LearnTest
