"""Check automatic two-ended folds and specific failure modes on edited C++."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

repo = Path(__file__).resolve().parents[2]
search = repo / "examples/terminal/search"
sample = search / "discovery/ends"
cpp = (sample / "search.cpp").read_text()
spec = (sample / "Spec.lean").read_text()
cli = repo / ".lake/build/bin/theseus"


def check(work, name, source, claim=spec, reason=None):
    root = work / name
    root.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(root) + os.pathsep + paths,
               ELAN_TOOLCHAIN=(repo / "lean-toolchain").read_text().strip())

    def run(*cmd, reject=None):
        p = subprocess.run(cmd, cwd=root, env=env, text=True, capture_output=True)
        out = p.stdout + p.stderr
        if reject:
            if p.returncode != 1 or "error: " + reject not in out:
                raise RuntimeError(f"{name} expected {reject}\n{out[-2500:]}")
        elif p.returncode:
            raise RuntimeError(f"{name} failed\n{out[-2500:]}")

    (root / "search.cpp").write_text(source)
    run(cli, "import", "search.cpp", "Imported.lean", "--name", "App.program", "--library", "--write")
    with (root / "Imported.lean").open("a") as f:
        f.write('\ndef App.symbol := (App.program.funcs.head?.map (·.name)).getD ""\n')
    (root / "Spec.lean").write_text(claim)
    shutil.copy(search / "count/Proof.lean", root)
    for m in ("Imported", "Spec", "Proof"):
        run("lean", "-j1", "-DwarningAsError=true", "-o", f"{m}.olean", f"{m}.lean",
            reject=reason if m == "Proof" else None)
    if not reason:
        run("leanchecker", "Imported", "Spec", "Proof")
    print(name, reason or "replayed", flush=True)


if __name__ == "__main__":
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True, cwd=repo).strip()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        check(work, "less", cpp.replace("== key", "< key"),
              spec.replace("xs.count key", "xs.countP (fun x => decide (x < key))")
                  .replace("objective [7,1,7] 7 = 2", "objective [7,1,7] 7 = 1"))
        check(work, "consume_miss", cpp.replace("data[lo] == key) {\n            ++count;",
                                                "data[lo] != key) {"))
        check(work, "wrong_end_test", cpp.replace("data[hi] == key", "data[hi] != key"),
              reason="endpoint count disagrees with the path")
        check(work, "stalled", cpp.replace("++lo;", "lo = lo;"), reason="strict decrease")
        check(work, "out_of_range", cpp.replace("data[hi] ==", "data[hi + 1] =="),
              reason="array index bound")
