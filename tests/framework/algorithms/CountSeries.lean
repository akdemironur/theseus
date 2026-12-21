import Theseus.Logic.GuardRules
import CountValidation
import CountStack

/-! Recover the entire memory after a call without imposing a normal form
on the tree of sparse values in the written cursor. This allows the next
call to read the same arrays and a different pair of iterators. -/
namespace Theseus.Tests.CountStack
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection CountExpressions
open Library Logic Logic.Indexed Logic.Iter CoreLife RollbackTrace

open Validation
open scoped Logic.Guard
abbrev Cells := Std.TreeMap Nat Value

def replaceCells (m : Memory) (j : Nat) (c : Cells) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some {blockAt m j with cells := c})}

theorem singleWrite {m out : Memory} {j : Nat} {b : Block}
    (ch : Changes m out 0 (· = j)) (present : m.blocks[j]? = some (some b)) :
    ∃ c, out = replaceCells m j c := by
  obtain ⟨c,entry⟩ := ch.shape j b present
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  have eq : out.blocks = (replaceCells m j c).blocks := by
    apply Array.ext_getElem?
    intro i
    by_cases e : i = j
    · subst i
      have same : blockAt m j = b := by simp [blockAt,present]
      simp [entry,replaceCells,bound,same]
    · simp only [replaceCells,Array.getElem?_setIfInBounds_ne (Ne.symm e)]
      by_cases lt : i < m.blocks.size
      · exact ch.same i lt e
      · have size := ch.size
        rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  refine ⟨c,?_⟩
  exact congr (congrArg Memory.mk eq) ch.scopes

def reserve (m : Memory) (n : Nat) : Memory :=
  {m with blocks := ⟨m.blocks.toList ++ List.replicate n none⟩}

theorem padded (m : Memory) (n : Nat) : Method.padded m n = reserve m n := by
  have eq : Object.holes m.blocks n = (reserve m n).blocks := by
    induction n with
    | zero => simp [Object.holes,reserve]
    | succ n ih =>
      rw [Object.holes,ih]
      apply Array.ext'
      simp [reserve,List.replicate_succ']
  exact congrArg (fun bs => Memory.mk bs m.scopes) eq

def after (m : Memory) (j cost : Nat) (c : Cells) :=
  reserve (replaceCells m j c) cost

def rawI (a : Cells) := after setup 3 2 a
def rawU (a b : Cells) := after (rawI a) 5 2 b
def objI (a b c : Cells) := after (rawU a b) 8 15 c
def objU (a b c d : Cells) := after (objI a b c) 12 15 d
def returned := State.live [] [.unit] (reserve {} 48)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem retireAll (a b c d : Cells) :
    To Pair.a (.live finishCode [] (objU a b c d)) returned :=
  Silent.sound (n := 29) (by guard_eq)

#print axioms retireAll
end Theseus.Tests.CountStack
