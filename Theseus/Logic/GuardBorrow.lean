import Theseus.Logic.GuardLifecycle

namespace Theseus.Logic.Guard

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def continuation (k : Code) : Code := [.leave, .endCall fn .int] ++ k

theorem invoke_attempt (i : Info) (order : List Nat) (args : Stack) (k : Code)
    (vs : Stack) (c : Caller) (n a b : Int)
    (h : gather order args = ([.loc x,.num a,.num b],vs)) :
    To restore (.live (.invoke i fn order :: k) args (c.mem n))
      (.live (statements.map Instr.exec ++ continuation k) vs (entering c n a b).enter) := by
  refine To.step (u := .live (.exec body :: .endCall fn .int :: k) vs (entering c n a b)) ?_ rfl ?_
  · change [invoke restore i fn order k args (c.mem n)] = _
    simp only [invoke,h]
    rfl
  guard_block

def y : Param := ⟨"d8",.int,false⟩
def callInfo : Info := ⟨.int,.prvalue,"tests/fixtures/logic/restore.cpp:13:13"⟩

def ready (c : Caller) (n a b : Int) : Memory :=
  localMem c n a b (n+1) (integer (n+1) y.id)

/-- The guard's reference aliases x. Its copy does not change when
the callee writes the referent. The declaration owns a separate y. -/
theorem borrow (bump : Bump restore) (c : Caller) (n a b : Int)
    (fit : Fits n) (room : n < 2147483647) (k : Code) (vs : Stack) :
    To restore (.live (.exec statements[1]! :: k) vs (constructed c n a b))
      (.live k vs (ready c n a b)) ∧
    Obligation (ready c n a b) n ∧ (ready c n a b).load (.loc x) = .ok (.num (n+1)) := by
  refine ⟨?_,borrower_preserves ..,rfl⟩
  have h : HasInt (localMem c n a b n reserved) x (c.cell n) n :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have call := bump callInfo (.initLocal callInfo y (addr 9) :: k) vs _ _ _ n h fit room
  refine Segment.trans (v := []) (w := []) ?_ (call.trans ?_)
  · guard_block
  · guard_block

def comparisonInfo : Info := ⟨.bool,.prvalue,"tests/fixtures/logic/restore.cpp:14:9"⟩

def raiseStmt : Stmt :=
  match statements[2]! with
  | .branch _ yes _ => yes
  | _ => .skip

def choose : Instr := .choose comparisonInfo [.exec raiseStmt] [.exec .skip]

/-- Two operand orders, both reading the by-value parameter cells. -/
theorem compare_params (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    To restore (.live (.exec statements[2]! :: k) vs (ready c n a b))
      (.live (choose :: k) (boolean (a < b) :: vs) (ready c n a b)) := by
  guard_next
  guard_fork <;> guard_block

end Theseus.Logic.Guard
