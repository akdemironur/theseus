import Theseus.CoreRejection
import Theseus.FixtureLifetime
import Theseus.RepairJoin

/-! Exercise the implications with concrete witnesses. These checks use
proved admissions, schedules and exact sets, with no additional search. -/
namespace Theseus

open CoreLife
namespace CoreLife.Repair.Join

private def mixed := exampleProgram [false,false,true]

-- Two independent parenthesized choices, a forced braced choice and
-- then the last constructor. Each read is at a different generation.
example : Accepted mixed := accepted _
example : Samples mixed 0 (initial mixed) [0,1,1] (.final (.normal 0)) :=
  schedules [false,false,true] (fun g => g == 1) true
example : Samples mixed 0 (initial mixed) [1,0,1] (.final (.normal 1)) :=
  schedules [false,false,true] (fun g => g == 0) false
example : ∃ t v o, Step mixed .all (initial mixed) t ∧
    Ledger.Walk mixed .all t v (.final o) ∧ Permitted o :=
  (accepted [false,false,true]).nonempty

-- The gap exception for resetting a local excludes references,
-- reading through a name and integer overflow in the literal.
private def setI (x : Expr) := Expr.binary Choice.lvalue "=" (.var Choice.lvalue "i") x
#guard effect (exampleProgram []) Choice.locals gap (setI (.lit num 0)) == some gap
#guard (effect (exampleProgram []) [⟨"i",.int,true⟩] gap (setI (.lit num 0))).isNone
#guard (effect (exampleProgram []) Choice.locals gap (setI (.var Choice.lvalue "i"))).isNone
#guard (effect (exampleProgram []) Choice.locals gap (setI (.lit num 2147483648))).isNone

end CoreLife.Repair.Join

namespace Ledger

-- Skipping constructor entry or reusing an aborted generation cannot
-- be justified by a projected history.
example : ¬ Protocol a g .ended [.reserved a (g+1),.published a (g+1)] (g+1) .live := by
  intro h
  obtain ⟨_,cases⟩ := h.retry
  rcases cases with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> cases e

example : ¬ Protocol a g .ended [.reserved a (g+1),.retired a (g+1),
    .reserved a (g+1),.started a (g+1),.published a (g+1)] (g+1) .live := by
  intro h
  have eq := h.count
  simp [reservations,Event.reservation] at eq

end Ledger

namespace Fixture
example : BothOwned retry (straight true) (.normal 123) :=
  retry_both ((retry_exact _ _).mpr (.inl ⟨rfl,rfl⟩))
example : BothOwned retry repaired (.normal 1425) ∧ TagBeforeThrow retry repaired (.normal 1425) := by
  have path := (retry_exact repaired (.normal 1425)).mpr (.inr ⟨rfl,rfl⟩)
  exact ⟨retry_both path,retry_before_throw path⟩

example : BothOwned ordered (straight true) (.normal 123) :=
  ordered_both ((ordered_exact _ _).mpr ⟨rfl,rfl⟩)
example : BothOwned escape interrupted termination ∧ TagBeforeThrow escape interrupted termination := by
  have path := (escape_exact interrupted termination).mpr (.inr ⟨rfl,rfl⟩)
  exact ⟨escape_both path,escape_before_throw path⟩
example : TagBeforeThrow gap unrepaired diagnostic :=
  gap_before_throw ((gap_exact _ _).mpr (.inr ⟨rfl,rfl⟩))

end Fixture
end Theseus
