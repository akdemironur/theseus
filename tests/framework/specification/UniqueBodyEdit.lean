import DropProgram
import UniqueBehavior

namespace TransferCheck.Dropped
open Theseus Logic Framework Framework.SpecCheck AllocationTrace Library.Unique Caller

def body (i : Input) : List Stmt :=
  let f := Caller.source "tests/framework/specification/drop.cpp"
  let pos := f.atPos 7 10
  let call := f.atPos 7 11
  [f.make 4 13 f.a i.initialCredit, f.move 5 13 f.b f.a, f.check 6 7 f.a 1,
   .ret (some (.cast (info .int pos) "LValueToRValue"
     (.unary (info .int pos .lvalue) "*" false
       (.call (info (.ptr .int) call) releaseName [addr call f.b]))))]

def source : SpecCheck.Source Input Reply where
  program := program
  selected := cpp_select% (definition program "main")
  index := 3
  bound i := Entry program (body i)
  result := Reply.code
  history := events

def abandoned : Cover.Test
  | [.acquire ⟨j,false,1⟩,.boundary [t]],.normal z =>
    decide (j ≠ 0 ∧ t = ⟨j,false,1⟩ ∧ z = 42)
  | _,_ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem complete : Cover.Tree program abandoned (initial program) [] :=
  Cover.sound (n := 400) (by decide +kernel)

theorem terminates (path : Nat → State) (begins : path 0 = initial program) :
    ¬ (∀ n, Step program .all (path n) (path (n+1))) := complete.finite path begins

theorem outcome : OutcomeLaw program leak := by
  intro w o path
  have ok := complete.every path
  unfold abandoned at ok
  split at ok
  · obtain ⟨_,rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨rfl,_,rfl⟩
  · contradiction

theorem replies (i : Input) (legal : transfer.Legal i) (y : Reply) :
    source.Actual i y ↔ y = leak :=
  observedReply rfl rfl rfl complete outcome i legal y

cpp_check_spec failsDisposal on source against transfer checks (.counterexample start leak) := by
  have legal : transfer.Legal start := by cpp_spec [transfer,start,Fits]
  have actual := (replies start legal leak).mpr rfl
  refine ⟨legal,?_,actual,?_⟩
  · exact ⟨by unfold Fits leak; decide, fun _ => by decide⟩
  · exact fun h => Bool.false_ne_true h.2

theorem refutation : ¬Correct source transfer := refuted failsDisposal

end TransferCheck.Dropped
