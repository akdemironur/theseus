import Theseus.Library.Mini.PopStep

open Theseus Theseus.Logic Theseus.Library.Mini

variable {q : Library.Mini.State} {x y : Item} {s : Site} {m : Memory}

example (ok : (q.push x).Legal) : ∀ i z, q.Borrow i z → z.loc ≠ x.loc :=
  Library.Mini.State.removed ok

example (ready : Ready m s (q.push x)) (ctx : Context m s (q.push x)) (p : Program) :
    Exec p Source.decrement m (Pop.lower m s q x) := Pop.before ready ctx

example {i : Nat} (view : q.Borrow i y) : (q.push x).Borrow i y := view.append x

-- Equal contents do not imply equal destructor identities. Reversing
-- the order matters even when the two stored values agree.
example (different : x.root ≠ y.root) :
    releases [x,y] = [y.entry,x.entry] ∧ releases [x,y] ≠ [x.entry,y.entry] := by
  refine ⟨rfl,?_⟩
  intro bad
  have eq : y.entry = x.entry := (List.cons.inj bad).1
  exact different (congrArg Addr.block (congrArg RollbackTrace.Ticket.addr
    (RollbackTrace.Event.entered.inj eq.symm)))

example (xs : List Item) (s : separated xs) : (releases xs).Nodup := releases_once s

-- Even when the diagnostic counter saturates, every destructor remains
-- present in the event word.
example : counted ⟨-1,-1,2147483646⟩ [x,y] = ⟨-1,-1,2147483647⟩ ∧
    (releases [x,y]).length = 2 := by
  constructor
  · change Budget.record (Budget.record ⟨-1,-1,2147483646⟩) = _
    decide
  · rfl
