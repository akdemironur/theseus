"""Fast regression suite after lake build. Full CLI replay runs separately in CI."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[1]
cli = repo / ".lake/build/bin/theseus"
env = dict(os.environ, LEAN_NUM_THREADS="1")


def run(*args, cwd=repo):
    print(*args, flush=True)
    subprocess.run(args, cwd=cwd, env=env, check=True)


def check_utf8(root):
    # Unlike a library import, the selected target also defines App.symbol.
    src = root / "decoder.cpp"
    shutil.copyfile(repo / "examples/interface/decoder.cpp", src)
    clang = shutil.which("clang++-22") or shutil.which("clang++")
    (root / "compile_commands.json").write_text(json.dumps([dict(
        directory=str(root), file=str(src), arguments=[clang, "-std=c++20", "-c", str(src)])]))
    run(cli, "init", cwd=root)
    run(cli, "inspect", "--function", "accept(int, int)", "--target", "gate", cwd=root)
    run(cli, "generate", cwd=root)
    gate = root / "verification/gate"
    imported = gate / "Imported.lean"
    run("lake", "env", "lean", "-j1", "--root", gate, "-o", imported.with_suffix(".olean"), imported)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, env=env, text=True)
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", here / "transfer/Utf8.lean"],
                   cwd=repo, env=dict(env, LEAN_PATH=str(gate) + os.pathsep + paths.strip()), check=True)


if __name__ == "__main__":
    for test in ("transfer/Check.lean", "footprint/Check.lean", "footprint/Effects.lean"):
        run("lake", "env", "lean", "-j1", "-DwarningAsError=true", here / test)
    with tempfile.TemporaryDirectory(prefix="theseus-transfer-") as tmp:
        check_utf8(Path(tmp).resolve())
    for family in ("discovery", "candidate", "memory", "symbolic", "requirements"):
        run(sys.executable, "-B", here / family / "check.py")
