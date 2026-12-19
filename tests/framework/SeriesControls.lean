import SeriesOpen

namespace Series
open Theseus Theseus.Framework.Automatic

-- Recover both receiver and prefix from the native unit. The result
-- excludes the terminal read and the final destruction.
def runCalls (op : Class.Unary Int) : Option (Class.Cursor Int) :=
  let code := statements stamp
  match code.head? with
  | some (.seq declarations) =>
    match declarations with
    | [.decl obj _] =>
      Class.Cursor.fold shape op delta obj.id (Class.Cursor.beginAt shape 1) code.tail.dropLast
    | _ => none
  | _ => none

def stale := { assign with name := assign.name ++ "_old" }
def gated := { assign with allowed := fun state _ => decide (state = 0) }

-- Synthetic charges isolate the prefix bound and the separate cost of
-- finishing. No concrete implementation is asserted for these contracts.
def priced (n : Nat) :=
  { assign with cost := fun _ x => if x = 42 then n else 2 }

def endAt (next : Nat) : Prop :=
  next + delta.cost 42 + shape.cleanup 42 ≤ 2^31

theorem counts :
    runCalls assign = some {state := 42, next := 9} ∧ 9 + delta.cost 42 + shape.cleanup 42 = 11 ∧
    runCalls stale = none ∧ runCalls gated = none ∧
    runCalls (priced (2^31-9)) = some ⟨42,2^31-2⟩ ∧ endAt (2^31-2) ∧
    runCalls (priced (2^31-8)) = some ⟨42,2^31-1⟩ ∧ ¬ endAt (2^31-1) ∧
    runCalls (priced (2^31-6)) = none := by
  unfold endAt
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl,by decide,rfl⟩

theorem exactBudget {V : Class.Realization shape}
    (storage : WithInt stamp (Class.table V))
    (start : Class.DefaultCtor stamp V)
    (change : Class.IntCall stamp V (priced (2^31-9)))
    (read : Class.Query stamp V delta) :
    Complete stamp 42 := by
  cpp_series storage start change read

-- Test the tactic itself on the same translated statements and goal.
example {V : Class.Realization shape}
    (storage : WithInt stamp (Class.table V))
    (start : Class.DefaultCtor stamp V)
    (read : Class.Query stamp V delta) :
    Class.IntCall stamp V assign → Complete stamp 42 := by
  fail_if_success
    have : Class.IntCall stamp V stale → Complete stamp 42 := by
      intro change
      cpp_series storage start change read
  fail_if_success
    have : Class.IntCall stamp V gated → Complete stamp 42 := by
      intro change
      cpp_series storage start change read
  fail_if_success
    have : Class.IntCall stamp V (priced (2^31-8)) → Complete stamp 42 := by
      intro change
      cpp_series storage start change read
  fail_if_success
    have : Class.IntCall stamp V (priced (2^31-6)) → Complete stamp 42 := by
      intro change
      cpp_series storage start change read
  intro change
  fail_if_success (have : Complete stamp 43 := by cpp_series storage start change read)
  cpp_series storage start change read

end Series
