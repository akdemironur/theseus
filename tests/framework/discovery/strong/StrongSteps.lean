import StrongCall
import StrongLoop
import Theseus.Framework.Discover

/-! Only the local environment is writable. Reads always refer back to the
    same input view. A subscript generates a separate bounds obligation. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

theorem atCell {c : View} {xs : List Int} {j : Nat} (same : c.xs = xs)
    (inside : j < xs.length) : c.xs[j]? = some (Mutable.cell xs j) := by
  rw [same]
  exact Mutable.cell_eq inside

end Theseus.Framework.Buffer.Scalar

namespace Theseus.Framework.Buffer.Discovery
open Lean Elab Tactic Meta

elab "scalar_ready " stage:str : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← getMainTarget)).headBeta
  let expected := if stage.getString == "successor" then ``Exists else ``Buffer.Scalar.Run
  unless target.isAppOf expected do
    let why := if target.isAppOf ``Logic.Fits then "signed arithmetic bound"
      else if target.isAppOf ``LT.lt then "index or allocation bound"
      else "execution premise"
    throwTacticEx `cpp_discover_scalar goal m!"unproved {why} before {stage.getString}"

macro "scalar_steps " same:term:arg : tactic =>
  `(tactic| focus
    repeat' first
      | apply Scalar.Run.returnChecked
      | (apply Scalar.Run.decrease
         case hit => cpp_range_hit
         case ty => rfl
         case old => rfl
         case result => rfl)
      | apply (Scalar.equal (t := .bool))
      | apply (Scalar.different (t := .bool))
      | apply (Scalar.greater (t := .bool))
      | apply (Scalar.atMost (t := .bool))
      | apply (Scalar.atLeast (t := .bool))
      | apply diffQuotient
      | apply quotient
      | apply product
      | apply sum
      | apply Scalar.atCell $same
      | cpp_scalar_step
      | (unfold Logic.Fits; simp only [Int.reduceToNat]; omega)
      | (apply nonnegative; omega)
    all_goals try (simp only [Int.reduceToNat]; omega))

end Theseus.Framework.Buffer.Discovery
