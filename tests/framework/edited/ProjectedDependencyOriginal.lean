import ProjectedDependency

namespace ProjectedDependency.Original

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem source :
    readAt 0 = some (Accumulator.valueDef.field.id,
      "examples/deterministic/a/accumulator.hpp:12:13") ∧
    readAt 1 = none := ⟨rfl,rfl⟩

run_cmd Lean.Elab.Command.liftCoreM (checkStep false)

/-- error: stepRun operand derivation disagrees with the selected source -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM (checkStep true)

#print axioms source
end ProjectedDependency.Original
