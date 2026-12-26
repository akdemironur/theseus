"""Benchmark discovery on the count, binary and two-ended example projects."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[1]
cases = {
    "count": """  probeStudy "count" scan bounds measures twins 4
  bench "prefix" scan bounds measures twins
  bench "comparisons" scan bounds remaining twins
  bench "sums" scan bounds (withSums remaining) twins
  let grid := (List.range 16).flatMap fun mask =>
    let q : Input := ⟨(List.range 4).map (fun i => if mask.testBit i then 7 else 4),7⟩
    (List.range 5).flatMap fun i => (List.range (i+1)).map fun c => (q,Head.mk i c)
  bench "grid" scan bounds measures grid""",
    "binary": """  probeStudy "binary" search bounds fields probes 3
  bench "binary" search bounds fields probes
  let grid := (List.range 5).flatMap fun a =>
    (List.range (5-a)).flatMap fun b =>
      let q : Input := ⟨List.replicate a 1 ++ List.replicate b 3 ++ List.replicate (4-a-b) 5,3⟩
      (List.range 5).flatMap fun hi =>
        (List.range (hi+1)).flatMap fun lo =>
          (List.range 4).map fun mid => (q,Head.mk lo hi mid)
  bench "binary-grid" search bounds fields grid""",
    "ends": """  probeStudy "ends" scan bounds (withSums measures) probes 4
  bench "window" scan bounds (withSums measures) probes"""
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
