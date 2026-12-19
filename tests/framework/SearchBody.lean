import Theseus.Applications.Seek.Implementation
import Theseus.Library.Search.Implementation

open Theseus Library.Search
example : type_of% (@Library.Search.generic) := @Applications.Seek.generic
example : type_of% (@Library.Search.implementation) := @Applications.Seek.implementation
private theorem symbols_eq (c : Selection) : Applications.Seek.symbols c = c.symbols := by
  have same (x y : Symbols) (a : x.equal = y.equal) (b : x.unequal = y.unequal)
      (loc : ∀ m, x.locals m = y.locals m) : x = y := by
    cases x
    cases y
    have e := funext loc
    simp only [Symbols.mk.injEq]
    exact ⟨a,b,e⟩
  cases c <;> apply same <;> first | rfl | intro m; cases m <;> rfl

example : type_of% (@Library.Search.reject_mixed_names) := by
  rw [← symbols_eq]
  exact Applications.Seek.reject_mixed_names

-- An incorrect invariant allowing a call on an empty suffix is
-- incompatible with the checked end-test transition.
open Applications.Seek.Operations
example {key : Int} {mode : Mode} {m out : Memory} {i : Nat} :
    ¬Tested mode key (i,[]) m true out := by intro h; cases h
example {key : Int} {mode : Mode} {m out : Memory} {i : Nat} {xs : List Int} :
    ¬Tested mode key (i,key::xs) m true out := by
  intro h
  cases h
  contradiction

-- A guard that returns false immediately can still consume slots.
example (i : Int) : Mode.slots .object i [i] = 7 := by
  simp [Mode.slots,Mode.width,Mode.extra,tests]
example (i : Int) : Mode.slots .object i [] = 6 := rfl
example (i : Int) : Mode.slots .raw i [] = 2 := rfl
