import ProjectedDependency

namespace ProjectedDependency.Edit

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem source :
    readAt 1 = some (Accumulator.valueDef.field.id,
      "examples/deterministic/a/accumulator.hpp:12:17") ∧
    readAt 0 = none := ⟨rfl,rfl⟩

run_cmd Lean.Elab.Command.liftCoreM (checkStep true)

/-- error: stepRun operand derivation disagrees with the selected source -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM (checkStep false)

#print axioms source
end ProjectedDependency.Edit
