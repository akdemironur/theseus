"""A successful public proof does not excuse an implementation dependency."""

import os
from pathlib import Path
import subprocess
import tempfile


def lean(*args, expect=""):
    result = subprocess.run(["lake", "env", "lean", "-R", root, *args],
                            text=True, capture_output=True, env=dict(os.environ, LEAN_PATH=root))
    if result.returncode != int(bool(expect)) or expect not in result.stdout:
        raise AssertionError(result.stdout + result.stderr)


# Exercise the same traversal as the project and generated proof audits.
checks = Path("tests/LogicDependencies.lean").read_text()
traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
with tempfile.TemporaryDirectory() as temporary:
    root = Path(temporary)
    helper = root / "Helpers.lean"
    helper.write_text("""import Theseus.Logic.Bump
open Theseus.Logic

theorem independent : True := True.intro
private opaque hidden : Bump reference := reference_bump
theorem reused : Bump reference := hidden
private theorem inType : reference_bump = reference_bump := rfl
""")
    lean("-o", helper.with_suffix(".olean"), helper)
    src = root / "Audit.lean"

    def check(command, failure=""):
        src.write_text("import Helpers\nimport Lean\nopen Lean\n" + traversal +
                       "\nrun_cmd Lean.Elab.Command.liftCoreM do\n" +
                       "  let old := [`Theseus.Logic.reference_bump]\n" + command + "\n")
        lean(src, expect=failure)

    check('  audit "ordinary" [`independent] old []')
    check('  audit "opaque" [`reused] old []', "opaque depends on Theseus.Logic.reference_bump")
    check("""  let env ← getEnv
  let some i := env.getModuleIdxFor? `independent | throwError "missing module"
  let roots := env.header.moduleData[i.toNat]!.constants.toList.map (·.name)
  let privateTypes := roots.filter (fun n => n.getString! == "inType")
  audit "private type" privateTypes old []""", "private type depends on Theseus.Logic.reference_bump")
    check("  importBarrier [`Helpers] [`Theseus.Logic.Bump]",
          "import implementation or witness module Theseus.Logic.Bump")
