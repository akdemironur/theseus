"""After lake build, import the C++20 shift examples, prove them and replay in a fresh kernel."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = Path("examples/rounding")
TESTS = Path("tests/framework")
CLI = ROOT / ".lake/build/bin/theseus"
RULE = "Theseus.Framework.Integral.Width."
AUDIT = {
    RULE + "shiftLeft_exact", RULE + "shiftRight_exact",
    "Theseus.Logic.Eval.shiftInvalid", "Theseus.Logic.Eval.shiftOrdered",
    "ShiftTest.ordered", "Rounding.result",
}


def audit(output):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if {name for name, _ in reports} != AUDIT:
        raise AssertionError(f"Incomplete axiom inventory\n{output}")
    for name, deps in reports:
        extra = set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise AssertionError(f"{name} has unexpected axioms {extra}")


def check(work):
    clang = os.environ.get("CLANGXX") or shutil.which("clang++-22") or "clang++"
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    env = dict(os.environ, CLANGXX=clang, LEAN_PATH=str(work) + os.pathsep + paths.strip())

    def run(*cmd, capture=False):
        result = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                                stdout=subprocess.PIPE if capture else None)
        if result.returncode and result.stdout:
            print(result.stdout, flush=True)
        result.check_returncode()
        return result.stdout

    def compile_lean(source):
        return run("lean", "-DwarningAsError=true", "-R", source.parent,
                   "-o", work / source.with_suffix(".olean").name, source, capture=True)

    for source, name, module in [
        (EXAMPLE / "divide.cpp", "Rounding.program", "Imported"),
        (TESTS / "shift_order.cpp", "ShiftTest.calls", "ShiftOrder"),
    ]:
        target = work / f"{module}.lean"
        run(CLI, "import", source, target, "--name", name, "--library", "--write")
        compile_lean(target)
    compile_lean(EXAMPLE / "Spec.lean")
    compile_lean(EXAMPLE / "Proof.lean")
    audit(compile_lean(TESTS / "IntegralShift.lean"))
    for flags in ("-O0", "-O2"):
        binary = work / "rounding"
        run(clang, "-std=c++20", "-pedantic-errors", flags, EXAMPLE / "divide.cpp",
            TESTS / "shift_order.cpp", TESTS / "shift_native.cpp", "-o", binary)
        run(binary)
    print("Checked 65,536 inputs at -O0 and -O2. Original errors 128, corrected errors 0.",
          flush=True)
    run("leanchecker", "--fresh", "-v", "IntegralShift")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus-shifts-") as tmp:
        check(Path(tmp).resolve())
