import OpenClient

namespace BitStack
open Theseus Logic Framework.Finite

/-- A program starting with an empty block cannot supply this caller's
    projected entry. The contradiction is independent of any provider. -/
theorem changedEntry {p : Program}
    (empty : initial p = .live [.exec (.block []), .endCall "main" .int] [] {}) :
    initial p ≠ .live [.exec entryBody, .endCall "main" .int] [] {} := by
  intro good
  have code := (State.live.inj (empty.symm.trans good)).1
  have block := Instr.exec.inj (List.cons.inj code).1
  cases block

open scoped Theseus.Framework.Finite.Parametric in
example {p : Program}
    (empty : initial p = .live [.exec (.block []), .endCall "main" .int] [] {})
    (_publicAPI : Interface api p) :
    initial p ≠ .live [.exec entryBody, .endCall "main" .int] [] {} := by
  fail_if_success
    have : VerifiedMain p (· = answer) (fun _ => False) := caller empty _publicAPI
  fail_if_success
    have : VerifiedMain p (· = answer) (fun _ => False) := by
      cpp_client finite using _publicAPI
  exact changedEntry empty

end BitStack
