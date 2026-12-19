import Theseus.Logic.Programs
import Theseus.Examples

/-!
Closed *existence* proofs. Only this direction uses bounded reductions.
The two non-default executions select one alternate successor at the first
fork. No assumption that the enumerator covered all choices is needed.
-/

namespace Theseus.Logic

/-- Follow single successors to the first fork, choose one edge there,
then use the ordinary interpreter for the rest of the witness. -/
private def viaFork (p : Program) (index : Nat) : Nat → State → Option Outcome
  | 0, _ => none
  | n + 1, s =>
    match (successors p 3 s).1 with
    | [t] => viaFork p index n t
    | ts => ts[index]?.bind (run p n)

private theorem viaFork_sound {p : Program} {index n : Nat} {s : State} {o : Outcome}
    (h : viaFork p index n s = some o) : ∃ t, Reaches p .all s t ∧ Final t o := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [viaFork] at h
    split at h
    · rename_i t ht
      obtain ⟨u, hu, fin⟩ := ih h
      exact ⟨_, .cons (successors_sound p 3 s t (by rw [ht]; exact .head _)) hu, fin⟩
    · obtain ⟨t, ht, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, fin⟩ := run_sound (mode := .all) tail
      exact ⟨_, .cons (successors_sound p 3 s t (List.mem_of_getElem? ht)) hu, fin⟩

/-- A model-only test. Replace just the literal initializing x in the
translated reference caller with the largest representable signed int. -/
def overflow : Program :=
  match reference.funcs with
  | [bump, entry] =>
    match entry.body with
    | .block (.seq [.decl param (.lit info _)] :: rest) =>
      let body := Stmt.block (.seq [.decl param (.lit info 2147483647)] :: rest)
      { reference with funcs := [bump, { entry with body }] }
    | _ => reference
  | _ => reference

theorem overflow_same_bump : overflow.funcs.head? = reference.funcs.head? := rfl

set_option maxRecDepth 32768

theorem reference_witness : OutcomeOf reference (.normal 82) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem bumpMany_witness : OutcomeOf bumpMany (.normal 42) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem bumpManyPrefix_witness : OutcomeOf bumpManyPrefix (.normal 42) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem counter_witness : OutcomeOf counter (.normal 42) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem restore_throw_witness : OutcomeOf restore (.normal 79) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem restore_return_witness : OutcomeOf restore (.normal 83) :=
  viaFork_sound (index := 3) (n := 250) (by decide +kernel)

theorem orderFault_normal : OutcomeOf orderFault (.normal 42) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem orderFault_fault : OutcomeOf orderFault
    (.fault (.ub "examples/order_fault_right.cpp:8:22: division or remainder by zero")) :=
  viaFork_sound (index := 4) (n := 250) (by decide +kernel)

theorem overflow_witness : OutcomeOf overflow
    (.fault (.ub "examples/reference.cpp:1:24: signed integer overflow")) :=
  initial_sound (fuel := 250) (by decide +kernel)

end Theseus.Logic
