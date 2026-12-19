import Theseus.Library.Queue.Layout
import Theseus.Logic.CounterAPI

/-! Exact changes observable by a caller. The reference in try_pop has
no storage of its own. Only by-value parameters leave expired blocks. -/
namespace Theseus.Library.Queue
open Circular Logic Logic.Indexed

def retired (m : Memory) (n : Nat) : Memory := {m with blocks := Object.holes m.blocks n}

def Site.cell (s : Site) (i : Nat) : Addr := ⟨s.base.block,s.base.index+i⟩

def store (m : Memory) (s : Site) (q : Buffer Int) (f : Field) (v : Nat) : Memory :=
  put m (f.addr s) (f.image s q) (.num v)

def fill (m : Memory) (s : Site) (q : Buffer Int) (b : Block) (x : Int) : Memory :=
  put m (s.cell (slot q.capacity q.head q.count)) b (.num x)

def pushAfter (m : Memory) (s : Site) (q : Buffer Int) (b : Block) (x : Int) : Memory :=
  retired (store (fill m s q b x) s q .count (q.count+1)) 2

def moved (q : Buffer Int) : Buffer Int := {q with head := q.advance.head}

def popAfter (m : Memory) (s : Site) (q : Buffer Int) (a : Addr) (c : Block) (x : Int) : Memory :=
  let out := put m a c (.num x)
  let head := store out s q .head q.advance.head
  retired (store head s (moved q) .count q.advance.count) 1

variable {m : Memory} {s : Site} {q : Buffer Int} {a : Addr} {b c : Block} {x : Int}

theorem retired_size (m : Memory) (n : Nat) : (retired m n).blocks.size = m.blocks.size + n :=
  Object.holes_size m.blocks n

theorem retired_at (n : Nat) {j : Nat} (h : j < m.blocks.size) :
    (retired m n).blocks[j]? = m.blocks[j]? := Object.holes_at h n

namespace Ready

theorem retire (h : Ready m s q) (n : Nat) : Ready (retired m n) s q :=
  h.transport (fun _ _ hi => retired_at n (Nat.lt_of_le_of_lt hi h.layout.bound)) h.runtime

theorem filled (h : Ready m s q) (b : Block) (x : Int) : Ready (fill m s q b x) s q :=
  h.frame (a := s.cell _) (.inl h.layout.borrowed) b (.num x)

theorem increased (h : Ready m s q) (x : Int) :
    Ready (store m s q .count (q.count+1)) s (q.append x) :=
  h.write (r := q.append x) .count (by intro f ne; cases f <;> first | rfl | contradiction)

theorem pushed (h : Ready m s q) (b : Block) (x : Int) :
    Ready (pushAfter m s q b x) s (q.append x) :=
  ((h.filled b x).increased x).retire 2

theorem advanced (h : Ready m s q) :
    Ready (store m s q .head q.advance.head) s (moved q) :=
  h.write (r := moved q) .head (by intro f ne; cases f <;> first | rfl | contradiction)

theorem decreased (h : Ready m s (moved q)) :
    Ready (store m s (moved q) .count q.advance.count) s q.advance :=
  h.write (r := q.advance) .count (by intro f ne; cases f <;> first | rfl | contradiction)

theorem popped (h : Ready m s q) (outside : s.outside a) (c : Block) (x : Int) :
    Ready (popAfter m s q a c x) s q.advance :=
  (h.frame outside c (.num x)).advanced.decreased.retire 1

end Ready
end Theseus.Library.Queue
