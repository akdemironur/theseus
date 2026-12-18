import Theseus.Checkpoint
import Theseus.RollbackCheck
import Theseus.RollbackExample

namespace Theseus.RollbackExample
open RollbackTrace

def first : Ticket := ⟨⟨3, 0⟩, 0, "~First"⟩
def last : Ticket := ⟨⟨4, 0⟩, 0, "~Last"⟩

def expected (escape : Bool) : List Event :=
  [.adopted first, .adopted last, .entered last] ++
    if escape then [] else [.entered first]

def result (escape : Bool) : Outcome :=
  if escape then .terminated "exception escaped cleanup during unwinding" else .normal 42

def depth (escape : Bool) : Nat := if escape then 83 else 137

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem checked (escape : Bool) :
    Bounded (program escape) (exactWord (expected escape) (result escape))
      (depth escape) (initial (program escape)) [] := by
  apply certify_sound (arity := 2)
  cases escape <;> decide +kernel

theorem exact (escape : Bool) (w : List Event) (o : Outcome) :
    Walk (program escape) .all (initial (program escape)) w (.final o) ↔
      w = expected escape ∧ o = result escape :=
  (checked escape).exact

theorem outcome_iff (escape : Bool) (o : Outcome) :
    OutcomeOf (program escape) o ↔ o = result escape := by
  constructor
  · rintro ⟨t, reached, final⟩
    cases final
    obtain ⟨w, path⟩ := reaches_iff.mp reached
    exact ((exact escape w _).mp path).2
  · rintro rfl
    exact ⟨_, ((exact escape _ _).mpr ⟨rfl, rfl⟩).reaches, .done⟩

theorem every_prefix (escape : Bool) {w : List Event} {t : State}
    (path : Walk (program escape) .all (initial (program escape)) w t) :
    ∃ rest, expected escape = w ++ rest ∧
      Walk (program escape) .all t rest (.final (result escape)) :=
  (checked escape).prefix path

def earlyWord (second : Bool) : List Event :=
  if second then [.adopted first, .entered first] else []

def earlyResult (second : Bool) : Outcome := .normal (if second then 2 else 0)

set_option maxRecDepth 32768 in
/-- No adoption or destructor entry is observed for the selected leaf,
even with an outstanding declaration suffix. -/
theorem early_checked (second : Bool) :
    Bounded (early second) (exactWord (earlyWord second) (earlyResult second))
      137 (initial (early second)) [] := by
  apply certify_sound (arity := 2)
  cases second <;> decide +kernel

theorem early_iff (second : Bool) (w : List Event) (o : Outcome) :
    Walk (early second) .all (initial (early second)) w (.final o) ↔
      w = earlyWord second ∧ o = earlyResult second :=
  (early_checked second).exact

end Theseus.RollbackExample
