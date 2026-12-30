"""Exercise independent CMake selections using the SDK or the build-tree CLI.

python3 -B tests/terminal/target_entries.py /absolute/path/to/theseus
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(exe, app):
    fixture = Path(__file__).resolve().parents[2] / "examples/terminal/configuration"
    shutil.copytree(fixture, app)
    (app / "other.cpp").write_text("int other(int x) { return x; }\n")
    with (app / "CMakeLists.txt").open("a") as source:
        source.write("\nadd_library(other STATIC other.cpp)\n"
                     "target_compile_features(other PRIVATE cxx_std_20)\n")
    compiler = os.environ.get("CLANGXX", "clang++-22")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, check=True)

    def run(*args, expect, failed=False):
        result = subprocess.run([exe, *args, "--json"], cwd=app, text=True,
                                capture_output=True, timeout=360)
        assert result.stdout, result.stderr
        data = json.loads(result.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert data["status"] == expect and result.returncode == int(failed), (
            args, result.stdout[:2000], result.stderr)
        return data

    config = app / ".theseus/project.json"
    run("init", "--target", "../bad", "--entry", "0", expect="invalid_input", failed=True)
    rows = run("init", "--target", "seven", "--tu", "selected value.cpp",
               expect="ambiguous", failed=True)["choices"]
    assert not config.exists()
    indices = {n: str(next(row["index"] for row in rows if f"-DCHOICE={n}" in row["argv"]))
               for n in [7, 8]}

    # The first scoped init seeds the default and selects the pinned target.
    locks = {}
    for name, n in [("seven", 7), ("eight", 8)]:
        init = run("init", "--target", name, "--entry", indices[n], expect="initialized")
        assert init["target"] == name
        selected = run("inspect", "--function", "configured(int)", expect="selected")
        assert selected["target"] == name and selected["entry"] == init["entry"]
        run("generate", expect="generated")
        for file in ("Spec.lean", "Proof.lean"):
            text = (fixture / file).read_text().replace(".num 7", f".num {n}")
            (app / "verification" / name / file).write_text(text)
        locks[name] = run("lock", expect="locked")["lock"]
    assert locks["seven"] != locks["eight"]
    shared = run("inspect", "--target", "shared", expect="candidates")
    assert "-DCHOICE=7" in shared["entry"]["flags"]

    # A separate translation unit coexists with both configurations.
    run("init", "--target", "identity", "--tu", "other.cpp", expect="initialized")
    run("inspect", "--function", "other(int)", expect="selected")
    other = run("generate", expect="generated")
    default = run("init", "--tu", "other.cpp", expect="initialized")
    assert default["next"].startswith("theseus inspect --target ")
    assert run(*default["next"].split()[1:], expect="candidates")["entry"] == other["entry"]
    shared = run("inspect", "--target", "shared", expect="candidates")
    assert shared["entry"] == other["entry"]
    for name, lock in locks.items():
        replay = run("replay", "--target", name, "--expect-lock", lock, expect="verified")
        assert replay["lock"] == lock

    # Rebinding exactly one target must still reach the existing source drift check.
    run("init", "--target", "seven", "--entry", indices[8], expect="initialized")
    assert run("generate", expect="stale", failed=True)["diff"]
    unchanged = run("generate", "--target", "identity", expect="generated")
    assert unchanged["translation"] == other["translation"]
    run("generate", "--target", "eight", expect="generated")

    # Invalid pins, including explicit null, must never select the shared row.
    original = json.loads(config.read_text())
    for broken in (None, {"seven": None}, {"seven": {}}, {"seven": {"entry": "0"}}):
        config.write_text(json.dumps({**original, "targetEntries": broken}))
        run("inspect", "--target", "seven", expect="invalid_input", failed=True)
    original["targetEntries"]["seven"]["identity"] = "0" * 64
    config.write_text(json.dumps(original))
    stale = run("inspect", "--target", "seven", expect="stale", failed=True)
    assert "--target seven" in stale["message"] and stale["choices"]
    print("Independent build selections, lock replay and stale selection checks passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus-entries-") as root:
        exercise(Path(sys.argv[1]).resolve(strict=True), Path(root) / "test app")
