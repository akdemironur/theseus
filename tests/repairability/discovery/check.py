"""Run after lake build theseus Theseus.Repairability.DiscoveryFinite."""
import os
from pathlib import Path
import subprocess
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[2]
cli = repo / ".lake/build/bin/theseus"

with tempfile.TemporaryDirectory() as tmp:
    env = os.environ.copy()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True)
    env.update(LEAN_PATH=tmp + os.pathsep + paths.strip(), LEAN_NUM_THREADS="1")
    for name, src in (("Decoder", repo / "examples/interface/decoder.cpp"), ("Calls", here / "calls.cpp")):
        module = Path(tmp) / (name + ".lean")
        subprocess.run([cli, "import", src, module, "--name", name + ".program", "--library",
                        "--write"], cwd=repo, env=env, check=True)
        subprocess.run(["lean", "--root", tmp, "-o", module.with_suffix(".olean"), module],
                       cwd=repo, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", here / "Check.lean"],
                   cwd=repo, env=env, check=True)
