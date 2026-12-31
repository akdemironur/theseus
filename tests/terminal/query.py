"""Exercise semantic query contracts against a real CMake build and the CLI."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from diff_query import check_named_queries


ROOT = Path(__file__).resolve().parents[2]
COMPARISONS = {"ne": "!=", "le": "<=", "gt": ">", "ge": ">="}


def exercise(app, exe):
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    env = dict(os.environ, PATH=f"{Path(compiler).parent}{os.pathsep}{os.environ['PATH']}")
    search = ROOT / "examples/terminal/search"
    shutil.copy(search / "CMakeLists.txt", app)
    variants = ROOT / "tests/framework/scalar-auto/variants.cpp"
    source = (search / "search.cpp").read_text()
    count = source[source.index("int count_equal("):]
    for suffix, op in COMPARISONS.items():
        source += "\n" + count.replace("count_equal", "count_" + suffix).replace("==", op)
    (app / "search.cpp").write_text(source + "\n" + variants.read_text() +
                                    "\nint identity(int x) { return x; }\n")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, env=env, check=True)

    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=app, env=env,
                             text=True, capture_output=True, timeout=360)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert result["schema"] == "theseus.project/v1"
        assert (result["status"], run.returncode) == (expect, code), (
            args, run.stderr, str(result)[:2000])
        return result

    def select(function, target):
        cli("inspect", "--function", function, "--target", target, expect="selected")
        return app / "verification" / target

    cli("init", expect="initialized")
    select("after", "upper")
    upper = cli("generate", "--contract", "upper-bound", expect="generated")
    assert upper["contract"]["roles"] == ["length", "key", "data"]
    cli("check", expect="checked")
    for suffix in COMPARISONS:
        select("count_" + suffix, suffix)
        cli("generate", "--contract", "count-" + suffix, expect="generated")
        cli("check", expect="checked")

    for function, name, slots in [("count_equal", "count-equal", 5), ("lower_bound", "lower-bound", 6)]:
        folder = select(function, function)
        generated = cli("generate", "--contract", name, expect="generated")
        assert set(generated["created"]) == {"Spec.lean", "Proof.lean"}
        assert generated["contract"]["name"] == name
        assert generated["contract"]["roles"] == ["data", "length", "key"]
        assert generated["contract"]["slots"] == slots
        assert not (folder / "contract.lock.json").exists()
        assert cli("generate", "--contract", name, expect="generated")["created"] == []
        lock = cli("lock", expect="locked")
        assert lock["boundary"]["profile"] == "semantic"
        verified = cli("trust", "--expect-lock", lock["lock"], expect="verified")
        assert verified["trust"]["statement"] == lock["boundary"]
        assert verified["trust"]["replay"] == "empty-kernel"

    folder = select("below", "reordered")
    generated = cli("generate", "--contract", "count-lt", expect="generated")
    assert generated["contract"]["roles"] == ["key", "data", "length"]
    cli("check", expect="checked")

    targets = {"count-equal": "count_equal", "count-lt": "reordered", "lower-bound": "lower_bound",
               "upper-bound": "upper", **{f"count-{suffix}": suffix for suffix in COMPARISONS}}
    check_named_queries(exe, {name: app / "verification" / target / "Spec.lean"
                              for name, target in targets.items()})

    spec, proof = folder / "Spec.lean", folder / "Proof.lean"
    custom = spec.read_text() + "\n-- Handwritten change\n"
    spec.write_text(custom)
    cli("generate", "--contract", "count-lt", expect="conflict", code=1)
    assert spec.read_text() == custom
    proof.unlink()
    cli("generate", "--contract", "count-lt", expect="conflict", code=1)
    assert spec.read_text() == custom and not proof.exists()

    folder = select("identity", "unary")
    cli("generate", "--contract", "typo", expect="invalid_input", code=1)
    cli("generate", "--contract", "count-equal", expect="unsupported", code=1)
    assert not (folder / "Spec.lean").exists() and not (folder / "Proof.lean").exists()

    # The requested objective must survive even when the implementation disagrees.
    select("count_equal", "mismatch")
    cli("generate", "--contract", "count-lt", expect="generated")
    failed = cli("check", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(root).resolve(), Path(sys.argv[1]).resolve(strict=True))
