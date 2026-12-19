import Theseus.Library.Queue.Links
import Theseus.Library.Queue.Methods

/-! Reuse exactly one representation and one proof per method. -/
open Theseus Theseus.Library.Queue Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)

example : Push clientA concrete := push_spec linkA
example : Push clientB concrete := push_spec linkB
example : Pop clientA concrete := pop_spec linkA
example : Pop clientB concrete := pop_spec linkB
example : Size clientA concrete := size_spec linkA
example : Size clientB concrete := size_spec linkB

-- The two objects may be unrelated, yet one shared spare cell is enough
-- to contradict the pair of exclusive borrows, even with empty queues.
example {s t : Site} {g h : Nat} {γ : GName}
    (same : Indexed.advance s.base 2 = t.base) :
    representation s g 3 γ [] ∗ representation t h 1 γ [] ⊢ False := by
  iintro H
  ihave %ne := representation.disjoint (i := 2) (j := 0) (by decide) (by decide) $$ H
  exact (ne same).elim
