"""Run after lake build theseus Theseus.Repairability.Requirements."""
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
cli = repo / ".lake/build/bin/theseus"

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = os.environ.copy()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True)
    env.update(LEAN_PATH=tmp + os.pathsep + paths.strip(), LEAN_NUM_THREADS="1")

    def lean(*args, check=True):
        return subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=repo, env=env,
                              text=True, capture_output=not check, check=check)

    subprocess.run([cli, "import", here / "channel.cpp", work / "Imported.lean",
                    "--name", "App.program", "--library", "--write"], cwd=repo, env=env, check=True)
    lean("--root", tmp, "-o", work / "Imported.olean", work / "Imported.lean")
    lean("--run", here / "Check.lean", tmp)
    lean("--root", tmp, "-o", work / "Spec.olean", work / "Spec.lean")
    lean(work / "Proof.lean")
    for name in ["Missing", "Forged"]:
        bad = lean(work / f"{name}.lean", check=False)
        assert bad.returncode and "not definitionally equal" in bad.stdout + bad.stderr, bad
