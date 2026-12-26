"""Benchmark discovery on two existing runs. Pass count and binary project directories."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[1]
cases = {
    "count": """  bench "prefix" scan bounds measures twins
  bench "comparisons" scan bounds remaining twins
  bench "sums" scan bounds (withSums remaining) twins""",
    "binary": """  bench "binary" search bounds fields probes"""
}


def benchmark(kind, project, paths):
    diagnosis = project.resolve() / "diagnosis"
    if not (diagnosis / "Diagnosis.olean").is_file():
        raise SystemExit(f"Run examples/terminal/search/discovery/run.py --target {kind} --out {project}")
    env = dict(os.environ, LEAN_PATH=str(diagnosis) + os.pathsep + paths, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory() as tmp:
        bench = Path(tmp) / "Bench.lean"
        bench.write_text((here / "Bench.lean.in").read_text().replace("@CASES@", cases[kind]))
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--run", str(bench)],
                       cwd=repo, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for kind in cases:
        parser.add_argument(kind, type=Path)
    args = parser.parse_args()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True, cwd=repo).strip()
    for kind, project in vars(args).items():
        benchmark(kind, project, paths)
