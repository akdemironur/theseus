import Theseus.Header
import Theseus.Library.Ring.Layout
import Theseus.Library.Ring.Observers

/-! Instantiations for the four observers of the pinned upstream header. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

namespace Source

def empty : Expr :=
  .binary (info "565:16" .bool) "==" (read "565:16" sizeId)
    (.cast (info "565:26" .ulong) "IntegralCast" (.lit (info "565:26" .int) 0))

def full : Expr :=
  .binary (info "570:16" .bool) "==" (read "570:16" sizeId) (read "570:26" capacityId)

variable {p : Program} (link : Header.Linked library p)
include link

theorem size_def : p.funcs.find? (·.name == sizeName) =
    some (observer sizeName .ulong (read "575:16" sizeId)) := link.function rfl
theorem capacity_def : p.funcs.find? (·.name == capacityName) =
    some (observer capacityName .ulong (read "580:16" capacityId)) := link.function rfl
theorem empty_def : p.funcs.find? (·.name == emptyName) =
    some (observer emptyName .bool empty) := link.function rfl
theorem full_def : p.funcs.find? (·.name == fullName) =
    some (observer fullName .bool full) := link.function rfl

end Source

variable {p : Program} {m : Memory} {a : Addr} {b : Block}
variable {n cap : Nat}

theorem size (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) : Observation p m a sizeName (.num n) :=
  observe h rfl (Source.size_def link) (h.read count "575:16")

theorem capacity (link : Header.Linked library p) (h : Receiver m a b ringName)
    (limit : Word m b capacityId cap) : Observation p m a capacityName (.num cap) :=
  observe h rfl (Source.capacity_def link) (h.read limit "580:16")

theorem empty (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) : Observation p m a emptyName (boolean ((n : Int) == 0)) := by
  refine observe h rfl (Source.empty_def link) ?_
  exact Eval.binary (x := n) (y := 0) (h.read count "565:16")
    (Eval.cast Eval.lit (by decide) rfl) rfl rfl rfl rfl

theorem full (link : Header.Linked library p) (h : Receiver m a b ringName)
    (count : Word m b sizeId n) (limit : Word m b capacityId cap) :
    Observation p m a fullName (boolean ((n : Int) == (cap : Int))) := by
  refine observe h rfl (Source.full_def link) ?_
  exact Eval.binary (x := n) (y := cap) (h.read count "570:16") (h.read limit "570:26")
    rfl rfl rfl rfl

end Theseus.Library.Ring
