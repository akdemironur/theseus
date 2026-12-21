import tests.framework.PackageScope
import PackageRogue

open Lean Theseus.Tests

/-- error: out-of-scope module PackageRogue -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkPackage (← getEnv) [] []

/-- error: unexpected package registration PackageControl.hidden from PackageRogue in cpp_operation -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  checkPackage (← getEnv) [`PackageRogue] [``PackageControl.hidden]
