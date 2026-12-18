import Theseus.Concurrency

open Theseus.MP

#print axioms HB.rank
#print axioms hb_irrefl
#print axioms data_order_iff
#print axioms coherent
#print axioms joined
#print axioms writer_joined
#print axioms race_iff
#print axioms release_acquire_safe
#print axioms missed_visible
#print axioms data_visible
#print axioms result_visible
#print axioms eval_sound
#print axioms eval_complete
#print axioms eval_iff
#print axioms outcomes_iff
#print axioms release_acquire_outcomes
#print axioms relaxed_outcomes
#print axioms permitted_race_iff

namespace MessagePassingTests

def ra : Program := ⟨42, true, true⟩
def releaseOnly : Program := ⟨42, true, false⟩
def acquireOnly : Program := ⟨42, false, true⟩
def relaxed : Program := ⟨42, false, false⟩

-- Test the two possible atomic sources for each of the four order pairs.
#guard eval ra false == .returned 0
#guard eval ra true == .returned 42
#guard eval releaseOnly false == .returned 0
#guard eval releaseOnly true == .race
#guard eval acquireOnly false == .returned 0
#guard eval acquireOnly true == .race
#guard eval relaxed false == .returned 0
#guard eval relaxed true == .race
#guard outcomes ra == [.returned 0, .returned 42]
#guard outcomes relaxed == [.returned 0, .race]
#guard outcomes releaseOnly == [.returned 0, .race]
#guard outcomes acquireOnly == [.returned 0, .race]
#guard outcomes ⟨0, true, true⟩ == [.returned 0]
#guard outcomes ⟨0, false, false⟩ == [.returned 0, .race]
#guard outcomes ⟨-123, true, true⟩ == [.returned 0, .returned (-123)]

-- Only the right source in combination with both memory orders synchronizes.
example : ¬ Synchronizes ra false .storeFlag .loadFlag := by
  intro h
  cases h with
  | flag _ _ rf => cases rf

example : HB ra true .writeData .readData :=
  .trans (.sb .publish) (.trans (.sw (.flag rfl rfl .published)) (.sb (.branch rfl)))

example : ¬ HB releaseOnly true .writeData .readData := by
  simp [data_order_iff, releaseOnly]

example : ¬ HB acquireOnly true .writeData .readData := by
  simp [data_order_iff, acquireOnly]

example (p : Program) (observed : Bool) : ¬ HB p observed .readData .writeData :=
  fun h => absurd h.rank (by decide)

-- Joining both workers orders the main thread after their writes.
example : HB relaxed false .writeData .readResult := writer_joined _ _
example : HB ra true .writeResult .readResult := joined _ rfl

-- Data races are execution diagnostics. A missed publication skips the read.
example : ¬ DataRace relaxed false := by simp [race_iff]
example : DataRace relaxed true := by simp [race_iff, relaxed]
example : ¬ Permitted ra true .race := by
  rw [permitted_race_iff]
  exact release_acquire_safe 42 true

example (p : Program) : Permitted p false (.returned 0) :=
  .missed .initial (coherent p .initial) (by simp [race_iff]) (missed_visible p)

example : Permitted ra true (.returned 42) :=
  .observed .published (coherent ra .published) (release_acquire_safe 42 true)
    (data_visible ra rfl rfl) (result_visible ra)

example : Permitted relaxed true .race :=
  .race .published (coherent relaxed .published) (by simp [race_iff, relaxed])

example : ¬ Permitted relaxed true (.returned 42) := by
  rw [← eval_iff]
  decide

end MessagePassingTests
