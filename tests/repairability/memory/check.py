"""Run after building theseus and the Theseus.Repairability modules."""
import os
from pathlib import Path
import subprocess
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[2]
cli = repo / ".lake/build/bin/theseus"

with tempfile.TemporaryDirectory() as tmp:
    module = Path(tmp) / "Buffers.lean"
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True)
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + paths.strip(), LEAN_NUM_THREADS="1")
    subprocess.run([cli, "import", here / "buffers.cpp", module, "--name", "Buffers.program",
                    "--library", "--write"], cwd=repo, env=env, check=True)
    subprocess.run(["lean", "--root", tmp, "-o", module.with_suffix(".olean"), module],
                   cwd=repo, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", here / "Check.lean"],
                   cwd=repo, env=env, check=True)
