"""Check both the printed source and elaborated array definitions in independent projects."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sdk, runs = (Path(s).resolve(strict=True) for s in sys.argv[1:])
printer = sdk / "scripts/spec.py"
env = dict(os.environ, ELAN_TOOLCHAIN=(sdk / "lean-toolchain").read_text().strip())
for name in ["reverse", "buffers", "overlap", "dutch_flag"]:
    template = sdk / "examples/pilots" / name / "Spec.lean.in"
    case = runs / name / "original/pilots" / name / "verification" / name
    check = [sys.executable, "-B", printer, template, "--check"]
    subprocess.run([*check, case / "Spec.lean"], check=True)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(sdk / "lib/lean"), tmp])
        for stem in ["Imported", "Spec"]:
            shutil.copy(case / f"{stem}.lean", root)
            subprocess.run(["lean", "-o", f"{stem}.olean", f"{stem}.lean"],
                           cwd=tmp, env=env, check=True)
        subprocess.run(["lean", "--stdin"], cwd=tmp, env=env, text=True, check=True, input="""
import Spec
import Theseus.Framework.ArrayView
open Theseus.Framework.Buffer
example : App.intArray = Direct.intArray := rfl
example : App.frame = Direct.frame App.privateSlots := rfl
""")
        changed = root / "Spec.lean"
        changed.write_text(changed.read_text().replace("a.block ≠ 0", "True"))
        diff = subprocess.run([*check, changed], text=True, capture_output=True)
        assert diff.returncode == 1 and "a.block ≠ 0" in diff.stdout and "True" in diff.stdout
        print(name, "source, Lean equality and drift control passed", flush=True)
