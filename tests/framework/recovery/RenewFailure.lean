import RenewCancel
import Theseus.Examples
import Theseus.Logic.GuardRules
import Theseus.Logic.IntClients
import Theseus.Library.Catch

/-! The precompiled public placementRetry example throws during an
    initializer after incrementing n. Check the complete caller through
    that pending commit, including the operands abandoned by propagation. -/
namespace Theseus.Tests.Renew.Failure
open Logic Framework.LifetimeComposition Library
open scoped Logic.Guard
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev source := Examples.placementRetry
def i : Info := ⟨.int,.prvalue,"example"⟩
def l := {i with cat := Cat.lvalue}
def ptr := {i with ty := Ty.ptr .int}
def x : Addr := ⟨1,0⟩
def saved : Addr := ⟨2,0⟩
def n : Addr := ⟨3,0⟩
def ex := Catch.object 4
def read (id : String) := Expr.cast i "LValueToRValue" (.var l id)
def sum := Expr.binary i "+" (.binary i "+" (read "saved") (read "i")) (read "n")
def retry := Expr.place ptr "x" (some sum)
def result (again : Bool) :=
  if again then Expr.cast i "LValueToRValue" (.unary l "*" false retry) else read "x"
def body (again : Bool) := Stmt.block [.ret (some (result again))]
def rest : Code := [.exec (.ret (some (.lit i 1))),.leave,.endCall "main" .int]
def unwind (again : Bool) : Code :=
  .drop :: .leave :: .handler [(some ⟨"i",.int,false⟩,body again)] [] :: rest
def pending (again : Bool) : Code :=
  .eval (.lit i 0) :: .binary i "," false :: .binary i "," false ::
    .commitPlacement ptr "x" x :: unwind again
def outer : Scope := {names := [("n",n),("saved",saved),("x",x)],owned := [3,2,1]}
def block := {IntClients.reserved "x" with generation := 1}
def atThrow : Memory :=
  ⟨#[none,some block,some (IntClients.integer "saved" 7),some (IntClients.integer "n" 1),
    some (Dynamic.Rollback.errorBlock 34)],[{},outer,{}]⟩
def dead := {block with phase := Phase.ended}
def ended := {atThrow with blocks := atThrow.blocks.setIfInBounds 1 (some dead)}
def handling := (Catch.caught ended.leave "i" 34).enter
def returnCode : Code := [.jump .ret,.leave,.leave,.endCatch ex] ++ rest
def live := {IntClients.integer "x" 42 with generation := 2}
def published := {handling with blocks := handling.blocks.setIfInBounds 1 (some live)}
def empty : Memory := ⟨#[none,none,none,none,none,none],[{}]⟩

theorem first (again : Bool) : To (source again) (initial (source again))
    (.live (.propagate ex :: pending again) [.loc n] atThrow) := by
  guard_block

theorem abort : atThrow.cancelPlacement "x" x = .ok ended := rfl
theorem slot : Memory.IntSlot atThrow "x" x block := Memory.intSlot_iff.mp rfl
theorem scan (again : Bool) :
    nextUnwind ex (pending again) = .cleanup [.abortPlacement ptr "x" x] (unwind again) := rfl

theorem toCatch (again : Bool) : To (source again)
    (.live (.propagate ex :: unwind again) [.loc n] ended)
    (.live (.eval (result again) :: returnCode) [] handling) := by
  guard_block

theorem staleRead : To (source false)
    (.live (.eval (result false) :: returnCode) [] handling)
    (.final (.fault (.ub "example: object outside its lifetime"))) := by
  guard_block

theorem retried : To (source true)
    (.live (.eval (result true) :: returnCode) [] handling)
    (.live returnCode [.num 42] published) := by
  guard_block
  all_goals guard_fork <;> guard_block
  all_goals guard_fork <;> guard_block

theorem released : To (source true) (.live returnCode [.num 42] published)
    (.live [.jump .ret,.endCall "main" .int] [.num 42] empty) := by
  guard_block

#print axioms first
#print axioms toCatch
#print axioms staleRead
#print axioms retried
#print axioms released
end Theseus.Tests.Renew.Failure
