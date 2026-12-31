"""Execute the archived job inside an isolated checkout at the recorded revision."""
import os
from pathlib import Path
import subprocess
import sys

import yaml
from export import REV, TREE


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


if git("rev-parse", "HEAD") != REV or git("write-tree") != TREE or git("status", "--porcelain"):
    raise SystemExit("Start in a clean checkout of the pinned study tree")
workflow = yaml.safe_load(Path(".github/workflows/ci.yml").read_text())
job = workflow["jobs"][sys.argv[1]]
# Checkout and toolchain installation are supplied by the host workflow.
for step in job["steps"][2:]:
    print(step["name"], flush=True)
    env = dict(os.environ, **{k: str(v) for k, v in step.get("env", {}).items()})
    subprocess.run(["bash", "-eo", "pipefail", "-c", step["run"]], env=env, check=True)
