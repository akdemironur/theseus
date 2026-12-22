import TakeProgram
import UniqueBehavior

namespace TransferCheck.Readopted
open Theseus Logic Framework Framework.SpecCheck AllocationTrace Library.Unique Caller

def body (i : Input) : List Stmt :=
  let f := Caller.source "tests/framework/specification/take.cpp"
  [f.make 4 13 f.a i.initialCredit, f.move 5 13 f.b f.a, f.check 6 7 f.a 1,
   f.take 7 f.c f.b, .ret (some (Caller.read (f.atPos 8 10) (f.atPos 8 11) f.c))]

def source : SpecCheck.Source Input Reply where
  program := program
  selected := cpp_select% (definition program "main")
  index := 3
  bound i := Entry program (body i)
  result := Reply.code
  history := events

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem complete : Cover.Tree program accepts (initial program) [] :=
  Cover.sound (n := 500) (by decide +kernel)

theorem terminates (path : Nat → State) (begins : path 0 = initial program) :
    ¬ (∀ n, Step program .all (path n) (path (n+1))) := complete.finite path begins

theorem outcome : OutcomeLaw program done := by
  intro w o path
  have ok := complete.every path
  unfold accepts at ok
  split at ok
  · obtain ⟨_,rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨rfl,_,rfl⟩
  · contradiction

theorem replies (i : Input) (legal : transfer.Legal i) (y : Reply) :
    source.Actual i y ↔ y = done :=
  observedReply rfl rfl rfl complete outcome i legal y

theorem unchanged (i : Input) (legal : transfer.Legal i) (y : Reply) :
    source.Actual i y ↔ TransferCheck.source.Actual i y :=
  (replies i legal y).trans (originalReply i legal y).symm

theorem correct : Correct source transfer :=
  fun i y legal actual => TransferCheck.correct i y legal ((unchanged i legal y).mp actual)

def observations := source.Actual

cpp_check_spec sameDisposal on source against transfer checks (.equivalent observations) := by
  intro i legal y
  unfold observations
  rw [replies i legal y]
  cases y
  simp [transfer, done]

end TransferCheck.Readopted
