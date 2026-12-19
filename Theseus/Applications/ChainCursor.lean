import Theseus.Framework.SilentMethod
import Theseus.Applications.ChainAccess

/-! The completed prefix is rooted at a pointer outside the inner block.
    Transport the two chains through the cursor and iteration scopes. -/
namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed

abbrev resumeAt (m : Memory) (s : Site) (id : String) (ys : List Node) (count : Nat) :=
  parked (Method.frame cls s.loc .none m) id nodeTy (top ys) count

abbrev cursor (m : Memory) (s : Site) :=
  PointerLocal.addr (Method.frame cls s.loc .none m)

variable {m : Memory} {s : Site} {n : Node} {xs ys : List Node} {id key : String}
  {g count : Nat} {d : Addr} {b : Block} {t : Ty} {v w : Value}

theorem under (h : Ready m s xs) (ne : id ≠ "this") (ys : List Node) (count : Nat) :
    Environment m (resumeAt m s id ys count) s :=
  ((Environment.frame (arg := .none) h trivial).place ne _).pad count

theorem through (cell : Slot m d b g t .live v) :
    put (resumeAt m s id ys count) d b w = resumeAt (put m d b w) s id ys count := by
  have h : Slot (Method.frame cls s.loc .none m) d b g t .live v :=
    cell.transport (Method.prior (arg := .none) (a := s.loc) (cls := cls)
      (Array.getElem?_eq_some_iff.mp cell.present).choose) cell.runtime
  unfold resumeAt parked savedPtr
  rw [put_pad (PointerLocal.slot _ _ h),PointerLocal.commute _ _ _ h,put_frame cell]

theorem positioned (h : Ready m s xs) :
    Slot (resumeAt m s id ys count) (cursor m s) (PointerLocal.filled id nodeTy (top ys))
      0 ptrTy .live (.ptr (top ys)) := by
  have env := Environment.frame (arg := .none) h trivial
  exact parked.slot (nz env) env.self.runtime

theorem visible (ne : id ≠ key) :
    (savedPtr (resumeAt m s id ys count) key nodeTy n.loc).lookup id = .ok (.loc (cursor m s)) := by
  simpa [savedPtr,PointerLocal.place,Memory.lookup,List.findSome?,List.lookup,beq_eq_false_iff_ne.mpr ne] using
    (parked.lookup (m := Method.frame cls s.loc .none m) (t := nodeTy)
      (id := id) (a := top ys) (n := count))

theorem redirect (h : Ready m s (n::xs)) (ne : id ≠ "this") :
    let after := IntList.advance m s n xs
    put (savedPtr (resumeAt after s id ys count) key nodeTy n.loc)
      n.next (n.link (.ptr (top xs))) (.ptr (top ys)) =
    savedPtr (resumeAt (IntList.flip m s n xs ys) s id ys count) key nodeTy n.loc := by
  have env := under h.advance ne ys count
  dsimp only
  unfold savedPtr IntList.flip
  rw [PointerLocal.commute _ _ _ (env.slot h.held.next),through h.held.next]

theorem recorded (h : Ready m s xs) :
    put (savedPtr (resumeAt m s id ys count) key nodeTy n.loc)
      (cursor m s) (PointerLocal.filled id nodeTy (top ys)) (.ptr n.loc) =
    savedPtr (resumeAt m s id (n::ys) count) key nodeTy n.loc := by
  have env := Environment.frame (arg := .none) h trivial
  unfold savedPtr
  rw [PointerLocal.commute _ _ _ (positioned h)]
  exact congrArg (fun u => PointerLocal.place u key (PointerLocal.filled key nodeTy n.loc))
    (parked.updated (a := top ys) (b := n.loc) (id := id) (t := nodeTy) (n := count)
      (nz env) env.self.runtime)

end Theseus.Applications.Nodes
