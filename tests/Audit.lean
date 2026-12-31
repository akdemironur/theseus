import Theseus.SDK

/-! Print a reviewable inventory of the public rules. LogicDependencies
also walks private definitions. The raw source check covers the complete
imported SDK, including the underlying execution model. -/
open Theseus

run_cmd do
  let modules := (← Lean.getEnv).header.moduleNames.filter (`Theseus).isPrefixOf
  for mod in modules do Lean.logInfo m!"SDK source {mod}"
  Lean.logInfo m!"SDK total {modules.size}"

#print axioms Behavior.exists_run
#print axioms Logic.Segment.sound
#print axioms Logic.To.sound
#print axioms Logic.Indexed.eval_read
#print axioms Logic.Indexed.eval_assign
#print axioms Logic.Indexed.write_frame
#print axioms Logic.Indexed.Rule.frame
#print axioms Logic.Indexed.slice.update
#print axioms Logic.Indexed.fresh_region
#print axioms Logic.Indexed.retire_region
#print axioms Logic.Indexed.borrow_cannot_free
#print axioms Logic.Indexed.wrong_generation
#print axioms Framework.Buffer.Scalar.implement
#print axioms Framework.Buffer.Scalar.Contract.order
#print axioms Framework.Buffer.Scalar.Contract.call
#print axioms Framework.Buffer.Scalar.Reads.atIndex
#print axioms Framework.Buffer.Scalar.Run.loop
#print axioms Framework.Buffer.Direct.Runs.loop
#print axioms Framework.Buffer.Direct.Runs.write
#print axioms Framework.Buffer.Direct.witness
#print axioms Framework.Buffer.Direct.recover
#print axioms Framework.Buffer.Direct.call
#print axioms Framework.MethodBody.enter
#print axioms Framework.MethodBody.saveField
#print axioms Framework.MethodBody.writeField
#print axioms Framework.MethodBody.savedValue
#print axioms Library.Unique.asset.exclusive
#print axioms Library.Unique.asset.borrow
#print axioms Library.Unique.asset.dispose
#print axioms Library.Unique.asset.stale
#print axioms Library.Dynamic.new_scalar_rule
#print axioms Library.Dynamic.delete_rule
#print axioms Library.Dynamic.Allocated.borrow_cannot_delete
#print axioms Framework.Counterexample.witness
#print axioms Framework.Counterexample.agrees

-- An unfinished call or a final fault supplies no return observation.
example (p : Program) (v : Value) (m : Memory) :
    Framework.Counterexample.check p (.live [.push v] [] m) 0 (fun _ _ => true) = false := rfl

example (p : Program) (fuel : Nat) :
    Framework.Counterexample.check p (.final (.fault (.ub "early"))) fuel (fun _ _ => true) =
      false := by cases fuel <;> rfl
