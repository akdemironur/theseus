"""Elaborate the independent table tests, then supply the linked list provider."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from axiom_report import check_axioms


def run(directory):
    work = Path(directory)
    source = Path("tests/framework/Together.lean")
    units = ["tests.framework.Together", "TogetherLink"]
    output = work / source.with_suffix(".olean")
    output.parent.mkdir(parents=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-o", output, source], check=True)
    driver = Path("tests/framework/TogetherLink.lean.in").read_text()
    logic = Path("tests/LogicDependencies.lean").read_text()
    helpers = logic[logic.index("private def dependencies"):logic.index("/-- A public tactic")]
    code = driver.replace("-- DEPENDENCY CHECKS", helpers)
    target = work / "TogetherLink.lean"
    target.write_text(code)
    env = dict(os.environ, LEAN_PATH=directory)
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-R", work,
                           "-o", target.with_suffix(".olean"), target], env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode or check_axioms(code, proc.stdout, "Theseus") != 6:
        raise SystemExit(proc.stdout)
    result = subprocess.run(["lake", "env", "leanchecker", "-v", *units], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode or sorted(result.stdout.splitlines()) != sorted("replaying " + n for n in units):
        raise SystemExit(result.stdout)
    print("Checked four open table proofs, list provider, exact result and both modules")


if __name__ == "__main__":
    os.chdir(ROOT)
    with TemporaryDirectory() as folder:
        run(folder)
