import Theseus.Library.IntList.Environment
import Theseus.Library.IntList.Delete
import Theseus.Library.Padding

/-! Writes and releases below the current stack frame commute with
entering that frame. Expired iteration locals remain absent. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {arg : Method.Arg} {d a : Addr} {id : String}
  {n : Node} {j g : Nat} {b : Block} {t : Ty} {v w : Value} {count : Nat}

@[simp] theorem padded_size :
    (Method.padded m count).blocks.size = m.blocks.size + count := Method.padded_size

@[simp] theorem place_size :
    (PointerLocal.place m id b).blocks.size = m.blocks.size + 1 := Array.size_push _

@[simp] theorem enter_size : m.enter.blocks.size = m.blocks.size := rfl

@[simp] theorem frame_size : (Method.frame cls a arg m).blocks.size = m.blocks.size + arg.cost :=
  Method.frame_size

@[simp] theorem put_size : (put m d b w).blocks.size = m.blocks.size := by simp [put]

theorem put_pad (h : Slot m d b g t .live v) :
    put (Method.padded m count) d b w = Method.padded (put m d b w) count := Method.put_pad h

theorem put_frame (h : Slot m d b g t .live v) :
    put (Method.frame cls s.loc arg m) d b w = Method.frame cls s.loc arg (put m d b w) := by
  exact congrArg Memory.leave (Method.put_body (cls := cls) (a := s.loc) (arg := arg) (z := w) h)

theorem put_enter : put m.enter d b w = (put m d b w).enter := rfl

private theorem erase_push (h : n.root+2 < m.blocks.size) (x : Option Block) :
    (erase {m with blocks := m.blocks.push x} n).blocks = (erase m n).blocks.push x := by
  have lt : n.root+1 < m.blocks.size := by omega
  have lt' : n.root < m.blocks.size := by omega
  simp [erase,Node.data,Node.next,Array.setIfInBounds,Array.set_push,lt,lt',h,
    Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt lt',Nat.lt_succ_of_lt h]

theorem erase_place (h : n.root+2 < m.blocks.size) :
    erase (PointerLocal.place m id b) n = PointerLocal.place (erase m n) id b := by
  unfold PointerLocal.place PointerLocal.addr
  rw [erase.size]
  exact congrArg (fun bs => Memory.mk bs (({names := [(id,⟨m.blocks.size,0⟩)], owned := [m.blocks.size]} : Scope) :: m.scopes)) (erase_push h (some b))

theorem erase_pad (h : n.root+2 < m.blocks.size) :
    erase (Method.padded m count) n = Method.padded (erase m n) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have lt : n.root+2 < (Method.padded m count).blocks.size := by rw [padded_size]; omega
    exact congrArg (fun bs => Memory.mk bs m.scopes)
      ((erase_push lt none).trans (congrArg (fun u => u.blocks.push none) ih))

theorem erase_frame (h : n.root+2 < m.blocks.size) (one : arg.cost = 1) :
    erase (Method.frame cls s.loc arg m) n = Method.frame cls s.loc arg (erase m n) := by
  unfold Method.frame
  rw [erase.size]
  have eq := congrArg (fun bs => Memory.mk bs (Method.scope arg m.blocks.size :: m.scopes))
    (erase_push h (some (Method.self cls s.loc)))
  cases arg <;> first | exact eq | cases one

theorem erase_enter : erase m.enter n = (erase m n).enter := rfl

end Theseus.Library.IntList
