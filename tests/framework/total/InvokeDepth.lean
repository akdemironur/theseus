import Theseus.Framework.InvokeStore

namespace Theseus.Tests.InvokeDepth
open Lean

/- Check the implementation in the imported module, independently of how
   its depth check reports success or failure. -/
run_meta do
  let env ← getEnv
  let some idx := env.header.moduleNames.idxOf? `Theseus.Framework.InvokeStore
    | throwError "missing store module"
  let #[.defnInfo impl] := env.header.moduleData[idx]!.constants.filter fun d =>
      privateToUserName? d.name == some `Theseus.Framework.Invoke.exposeFacts
    | throwError "expected a unique private view traversal"
  let .safe := impl.safety | throwError "expected a checked definition"
  unless impl.value.getUsedConstants.contains ``Nat.brecOn do
    throwError "expected structural descent on depth, found {impl.value.getUsedConstants}"

def left (P : Nat → Prop) : Nat → Prop
  | 0 => P 0
  | n+1 => left P n ∧ P (n+1)

def right (P : Nat → Prop) : Nat → Prop
  | 0 => P 0
  | n+1 => P (n+1) ∧ right P n

/-- A leaf at depth 24 succeeds on either side. A second input gets its
    own budget. Each deepest proposition must come from the tactic. -/
theorem deepest (P Q : Nat → Prop) (a : left P 24) (b : right Q 24) : P 0 ∧ Q 0 := by
  cpp_view_facts [a,b]
  constructor <;> assumption

/-- error: view conjunction exceeds depth limit -/
#guard_msgs in
example (P : Nat → Prop) (a : left P 25) : P 0 := by
  cpp_view_facts [a]
  assumption

/-- error: view conjunction exceeds depth limit -/
#guard_msgs in
example (P : Nat → Prop) (b : right P 25) : P 0 := by
  cpp_view_facts [b]
  assumption

#print axioms deepest
end Theseus.Tests.InvokeDepth
