import CutMode
import CutRoute
import RecoverLifecycle

namespace Theseus.Applications.Restoration.Header
open Logic Logic.Guard Framework

theorem route (body : Stmt) (i : Info) (order : List Nat) (args : Stack) (k : Code)
    (vs : Stack) (c : Caller) (n a b : Int)
    (actual : gather order args = ([.loc x,.num a,.num b],vs))
    (available : escapesCleanup ex k = false)
    (fits : Fits n) (room : n < 2147483647) :
    Segment (unit body) (.live (.invoke i fn order :: k) args (c.mem n))
      (Guard.resume c n a b k vs) [event] := by
  have ctor : Exec (unit body) (first body) (entering c n a b).enter (constructed c n a b) := by
    cpp_construct
    all_goals exact of_decide_eq_true rfl
  have bump : Write (unit body) "bump" n (n+1) (n+1) := by cpp_verify
  cpp_cut_body actual [ctor, bump,
    guardDispose body c n a b (n+1) true, guardDispose body c n a b (n+1) false]
  all_goals unfold Guard.resume
  all_goals first
    | rw [ite_eq_left (by assumption)]
    | rw [ite_eq_right (by assumption)]
  all_goals rfl'

theorem routeAt (p : Program) (linked : p = unit (mainOf p)) : Route p :=
  linked.symm ▸ (show Route (unit (mainOf p)) from route (mainOf p))

end Theseus.Applications.Restoration.Header
