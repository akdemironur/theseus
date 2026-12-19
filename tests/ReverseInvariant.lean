import Theseus.Library.Reverse.Invariant
import Theseus.Library.Reverse.Instance

open Theseus Theseus.Library.Reverse

example : source.Matches program := matches_program
example : source.Valid := source_valid

-- A different declaration identity fails the entire function equation.
example : ¬ ({source with dataId := "other"} : Source).Matches program := by
  intro eq
  have same := Option.some.inj (matches_program.symm.trans eq)
  have ids := congrArg (fun f => f.params.map Param.id) same
  change ["d0","d1"] = ["other","d1"] at ids
  contradiction

example : ¬ ({source with tmpId := source.nId} : Source).Valid := by
  intro h
  have := h.distinct
  simp at this

example : variant 0 0 = 0 ∧ variant 0 1 = 0 ∧ variant 0 2 = 1 ∧ variant 0 3 = 1 :=
  by decide

example (x y : Int) : Invariant [x,y] [y,x] 1 1 :=
  ⟨[x], [], [y], by simp⟩

example (x y z : Int) : Invariant [x,y,z] [z,y,x] 1 2 :=
  ⟨[x], [y], [z], by simp⟩

-- The unchanged list cannot satisfy the post-swap invariant for this pair.
example : ¬ Invariant ([10,20] : List Int) [10,20] 1 1 := by
  intro h
  have := h.exit rfl
  contradiction
