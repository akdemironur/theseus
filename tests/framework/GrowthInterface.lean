import Theseus.Applications.Growth.Body
import Theseus.Library.Mini.GrowRules

open Theseus Library Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

-- Only this compatibility test imports the previous proof.
example : type_of% (@Grow.implementation) := @Applications.Rebuild.implementation
example : type_of% (@Grow.refused_rollback) := @Applications.Rebuild.refused_rollback

variable {p : Program} {m out : Memory} {s : Site} {q v : Mini.State}
  {x : Item} {cost i j : Nat} {b c d : Budget}

example (changed : Grow.Completed m out s q v cost) (old : q.Borrow i x) :
    ¬v.Borrow j x := by
  exact changed.invalidates old j

example (zero : b.allocations = 0) : ¬Copy.Refused b cost 72 c := by
  intro wrong
  cases wrong with
  | copy available => exact available zero

example (done : Copy.Passed b i c) (stop : Copy.Refused c cost 71 d) :
    ¬Grow.Enough b (i+1) :=
  Applications.Rebuild.insufficient done stop (Nat.lt_succ_self _)

namespace TransferChecks

variable {γ : GName} {P R : Assertion} {Q : Ensures} {w : Word}
  {start : Theseus.State} {k : Code} {vs : Stack} {ex : ExceptionObject}

-- Neither exception safety nor a normal post follows from reaching an
-- exit. Check the actual obligations and resume with independent facts.
example (path : Segment p start (resume k vs (.raised ex) out) w)
    (change : heap γ m ∗ P ⊢ |==> (heap γ out ∗ R))
    (_normal : R ⊢ Q (.value .unit) out w) (post : R ⊢ Q (.raised ex) out w) :
    Rule γ p start m P k vs Q := by
  cpp_settle path yielding R at Applications.Rebuild.Syntax.takeLast
  · guard_target = iprop(heap γ m ∗ P ⊢ |==> (heap γ out ∗ R))
    fail_if_success exact _normal
    exact change
  · guard_target = iprop(R ⊢ Q (.raised ex) out w)
    fail_if_success exact _normal
    exact post

example (_pending : Segment p start (.live (.leave :: k) vs out) w)
    (path : Segment p start (resume k vs (.ret .unit) out) w)
    (change : heap γ m ∗ P ⊢ |==> (heap γ out ∗ R))
    (post : R ⊢ Q (.ret .unit) out w) :
    Rule γ p start m P k vs Q := by
  fail_if_success cpp_settle _pending using change at Applications.Rebuild.Syntax.move
  cpp_settle path using change at Applications.Rebuild.Syntax.move
  guard_target = iprop(R ⊢ Q (.ret .unit) out w)
  exact post

end TransferChecks
