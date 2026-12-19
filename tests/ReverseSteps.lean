import Theseus.Library.Reverse.Steps
import Theseus.Library.Reverse.Instance

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Reverse

variable {m : Memory} {v : Vars} {bi bn b : Block} {g : Nat}

-- Even for n = 0, computing n - 1 is a defined signed subtraction.
example (h : At source m v 0 0 bi bn) :
    Eval program source.test m (boolean false) m :=
  h.test (Invariant.start ([] : List Int)) (by decide)

example (h : At source m v 0 1 bi bn) (x : Int) :
    Eval program source.test m (boolean false) m :=
  h.test (Invariant.start [x]) (by simp)

example (h : At source m v 0 2 bi bn) :
    Eval program source.test m (boolean true) m :=
  h.test (Invariant.start [10,20]) (by decide)

-- The two endpoint values and the continuation remain arbitrary.
example {x y : Int} (h : At source m v 0 2 bi bn) (room : m.blocks.size < 2^31)
    (lhs : Slot m (v.loc 0) b g .int .live (.num x))
    (rhs : Slot m (v.loc 1) b g .int .live (.num y)) (scalar : b.elements = none) :
    Exec program source.body m (after m v 0 2 bi bn b x y) :=
  exec_body h room (Invariant.start [x,y]) (by simp) (by change 0 < variant 0 2; decide) lhs rhs scalar

-- Ending a local's lifetime leaves a tombstone. The caller cannot
-- recycle that allocation identity to satisfy a budget for the next swap.
example (id : String) (x : Int) :
    (localMem m id (initialized id x)).leave.blocks.size ≠ m.blocks.size := by
  rw [local_leave]
  simp
