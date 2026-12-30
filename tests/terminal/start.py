"""Start two targets in an existing CMake build and exercise read-only outcomes."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(app, exe):
    search = Path(__file__).resolve().parents[2] / "examples/terminal/search"
    for name in ("CMakeLists.txt", "search.cpp"):
        shutil.copy(search / name, app)
    (app / "other.cpp").write_text(
        "int identity(int x) { return x; }\n"
        "int size(const int* xs, int n, int k) { int i=0; while(i<n) ++i; return n; }\n")
    with (app / "CMakeLists.txt").open("a") as cmake:
        cmake.write("\nadd_library(other STATIC other.cpp)\n"
                    "target_compile_features(other PRIVATE cxx_std_20)\n")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    env = dict(os.environ, PATH=f"{Path(compiler).parent}{os.pathsep}{os.environ['PATH']}")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, env=env, check=True)

    config = app / ".theseus/project.json"
    verification = app / "verification"

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None
                for root in (config.parent, verification) if root.exists()
                for p in [root, *root.rglob("*")]}

    def cli(*args, expect, code=0):
        before = snapshot() if code or expect == "preview" else None
        run = subprocess.run([exe, *args, "--json"], cwd=app, env=env, text=True,
                             capture_output=True, timeout=360)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        assert result["schema"] == "theseus.project/v1"
        assert (result["status"], run.returncode) == (expect, code), (args, str(result)[:2000])
        if before is not None:
            assert snapshot() == before, args
        return result

    query = ["--function", "count_equal", "--contract", "count-equal"]
    count = ["start", "--target", "count", *query]
    other = ["start", "--target", "other", "--function", "identity"]
    cli("start", "--function", "identity", expect="invalid_input", code=1)
    cli("start", "--target", "count", expect="invalid_input", code=1)
    cli(*other, "--tu", "other.cpp", "--contract", "count-equal", expect="unsupported", code=1)
    cli("start", "--target", "bad", "--function", "size", "--tu", "other.cpp",
        "--contract", "count-equal", expect="unsupported", code=1)
    rows = cli(*count, expect="ambiguous", code=1)["choices"]
    index = next(row["index"] for row in rows if Path(row["file"]).name == "other.cpp")
    count += ["--tu", "search.cpp"]
    other += ["--compile-commands", "build/compile_commands.json", "--entry", str(index)]
    preview = cli(*count, "--preview", expect="preview")
    assert not config.parent.exists() and not verification.exists()
    result = cli(*count, expect="generated")
    assert result["contract"]["name"] == "count-equal"
    assert result["contract"]["roles"] == ["data", "length", "key"]
    folder = verification / "count"
    assert (folder / "Spec.lean").read_text() == preview["spec"]
    assert (folder / "Proof.lean").read_text() == preview["proof"]
    assert not (folder / "contract.lock.json").exists()

    generic = cli(*other, "--preview", expect="preview")
    assert "THESEUS_DRAFT" in generic["spec"]
    cli(*other, expect="generated")
    assert (verification / "other/Spec.lean").read_text() == generic["spec"]
    cfg = json.loads(config.read_text())
    assert cfg["active"] == "other" and set(cfg["targets"]) == {"count", "other"}
    assert cfg["targetEntries"]["other"]["entry"] == index
    assert cfg["targetEntries"]["count"]["entry"] != index
    cli(*count, expect="conflict", code=1)

    # Reserve each kind of name independently, without a generated target.
    cli("init", "--target", "pinned", "--tu", "other.cpp", expect="initialized")
    cli("inspect", "--target", "selected", "--function", "count_equal", expect="selected")
    (verification / "owned").mkdir()
    (verification / "owned/Proof.lean").write_text("-- author work\n")
    for name in ("pinned", "selected", "owned"):
        cli("start", "--target", name, "--tu", "search.cpp", *query, expect="conflict", code=1)
    cli("check", "--target", "count", expect="checked")

    # Simultaneous agent registrations must both survive. A reused name wins once.
    requests = [("left", *count[3:]), ("right", *other[3:]), ("left", *count[3:])]
    children = [subprocess.Popen([exe, "start", "--target", *args, "--json"], cwd=app,
                                 env=env, text=True, stdout=subprocess.PIPE) for args in requests]
    responses = [json.loads(p.communicate(timeout=180)[0]) for p in children]
    assert sorted(r["status"] for r in responses) == ["conflict", "generated", "generated"], responses
    assert responses[1]["status"] == "generated"
    cfg = json.loads(config.read_text())
    for name, function in [("left", "count_equal"), ("right", "identity")]:
        assert cfg["targets"][name]["signature"].startswith(function + "(")
        assert cfg["targetEntries"][name]["entry"] == cfg["targetEntries"][
            "count" if name == "left" else "other"]["entry"]
        assert (verification / name / "Proof.lean").is_file()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(root).resolve(), Path(sys.argv[1]).resolve(strict=True))
