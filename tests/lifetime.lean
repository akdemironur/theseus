import Theseus.LifetimeExamples

/-! Regressions for static admission and for effects intentionally omitted
from the two-event rollback projection. -/

namespace Theseus.Lifetime.Examples
open RollbackTrace

#guard (check (table (.nested false)) "Owner").isSome
#guard (check (table (.nested true)) "Owner").isSome
#guard (check (table .complete) "Owner").isSome
#guard (check (table .outer) "Owner").isSome
#guard (check [{name := "T", members := []}] "T").isSome

-- Missing root, missing field type, repeated class and repeated field.
#guard (check (table .complete) "Absent").isNone
#guard (check [{name := "T", members := ["Missing"]}] "T").isNone
#guard (check [{name := "T", members := []}, {name := "T", members := []}] "T").isNone
#guard (check [{name := "T", members := ["U", "U"]}, {name := "U", members := []}] "T").isNone

-- By-value cycle, base syntax and an escaping destructor on a successful root.
#guard (check [{name := "T", members := ["U"]}, {name := "U", members := ["T"]}] "T").isNone
#guard (check [{name := "T", members := ["base:U"]}, {name := "base:U", members := []}] "T").isNone
#guard (check [{name := "T", members := [], escape := true}] "T").isNone

-- Different owners can have a member of the same class.
#guard (check [{name := "Root", members := ["L", "R"]}, {name := "L", members := ["T"]},
    {name := "R", members := ["T"]}, {name := "T", members := []}] "Root").isSome

private def assignments (p : Program) : Nat → State → Option (List Int)
  | _, .final _ => some []
  | 0, .live .. => none
  | fuel + 1, s => do
      let (_, next) ← step p s
      let tail ← assignments p fuel next
      match s, next with
      | .live (.binary _ "=" _ :: _) _ _, .live _ _ m =>
        let .num n ← ((m.lookup "g").bind m.load).toOption | none
        return n :: tail
      | _, _ => return tail

private def writes (c : Case) :=
  assignments (sample c) 512 (initial (sample c))

-- X writes 7, its helper writes 1 and its local catch writes 2. Only a
-- successful return through the inner rollback permits A to write 40.
#guard writes (.nested false) == some [7, 1, 2, 40]
#guard writes (.nested true) == some [7, 1, 2]
#guard writes .complete == some [7, 1, 2, 40]
#guard writes .outer == some [7, 1, 2, 40]

end Theseus.Lifetime.Examples

namespace Theseus.Lifetime

-- Failure below three active owners, with unused later siblings at
-- multiple levels. A completed sibling itself owns another record.
private def deep : List Class :=
  [{ name := "Top", members := ["L", "Mid", "Later"] },
   { name := "L", members := ["Leaf"], effect := {put := some 3} },
   { name := "Mid", members := ["Inner", "Later"] },
   { name := "Inner", members := ["Leaf", "Bad", "Later"] },
   { name := "Leaf", members := [], effect := {put := some 4} },
   { name := "Bad", members := [], fail := true, effect := {put := some 5} },
   { name := "Later", members := [], effect := {put := some 6} }]

#guard (check deep "Top").isSome
#guard Examples.assignments (program deep "Top") 512 (initial (program deep "Top")) ==
  some [4, 3, 4]

example {mode : Policy} {w : List RollbackTrace.Event} {o : Outcome}
    (run : RollbackTrace.Walk (program deep "Top") mode (initial (program deep "Top")) w (.final o)) :
    o = .normal 0 ∧ ∃ members root seen, CleanupOrder members root seen [] w :=
  check_normal (table := deep) (n := "Top") (check_accepted (by decide +kernel))
    (by simp [deep]) run

end Theseus.Lifetime
