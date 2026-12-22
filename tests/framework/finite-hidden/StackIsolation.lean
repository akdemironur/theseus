import StackConsumer

namespace BitStack.Abstract
open Theseus Logic Framework Framework.Finite

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  for mod in [`StackHeader, `StackProgram, `StackRepresentation, `StackLibrary,
      `OpenModel, `OpenClient, `OpenWitness, `Theseus.Framework.FiniteMode,
      `Theseus.Framework.FiniteLink, `Theseus.Library.Execution] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  for decl in [`BitStack.encode, `BitStack.api, `BitStack.states, `BitStack.header,
      `BitStack.program, `BitStack.operations, `BitStack.linked, `BitStack.witness,
      `BitStack.Abstract.encode, `BitStack.Abstract.api, `BitStack.Abstract.states,
      `BitStack.Abstract.operations, `BitStack.Abstract.linked] do
    if env.contains decl then throwError "implementation leak {decl}"

theorem changedEntry {p : Program} (empty : PublicEntry p (.block [])) :
    ¬ PublicEntry p entryBody := by
  intro good
  cases PublicEntry.unique empty good

example {p : Program} (empty : PublicEntry p (.block [])) (_spec : Hidden contract p) :
    ¬ PublicEntry p entryBody := by
  fail_if_success
    have : VerifiedMain p (· = answer) (fun _ => False) := caller empty _spec
  fail_if_success
    have : VerifiedMain p (· = answer) (fun _ => False) := by
      cpp_hidden_client using _spec
  exact changedEntry empty

/-- Counterfactual contract. Only the return value on a full push changes. -/
def fullSucceeds : Contract (List Bool) Command :=
  { contract with next := fun action xs =>
      match action with
      | .push _ => if xs.length < 2 then transition action xs else (xs,1)
      | _ => transition action xs }

set_option maxHeartbeats 25000000 in
theorem assumingFull {p : Program} (entry : PublicEntry p entryBody)
    (publicAPI : Hidden fullSucceeds p) :
    VerifiedMain p (· = 20121111) (fun _ => False) := by
  cpp_hidden_client using publicAPI

end BitStack.Abstract
