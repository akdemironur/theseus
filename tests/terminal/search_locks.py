"""Check two search contracts with the installed CLI and a fresh Lean process."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


# Build paths and compiler evidence vary. Pin the translated body (including
# symbol) and the exact spec. Both verifiers still check the full local lock.
SEARCH = {
    "lower_bound": ("aa389527d42de14d612d59cb9608f0b370589a1130c99205c5ad38ab0a500edd",
                    "05e22824f14116ce8fadcf789bebb67565ae8181ab8bbc1f245554b7091326bd"),
    "count_equal": ("3456d73ab434188b22a5eafef8f26931e24773e047c6699a6618e62eff4bb29e",
                    "55129aa9a793bdacddbb672aea499c0f9dfd51caf05e7247bac6a9930f401856"),
}


def check(sdk, app):
    def cli(*args):
        return json.loads(subprocess.check_output([sdk / "bin/theseus", *args, "--json"],
                                                  cwd=app, timeout=420))

    for file in ["CMakeLists.txt", "search.cpp"]:
        shutil.copy(sdk / "examples/terminal/search" / file, app)
    # Fix the ABI even on macOS. This project only builds a static library.
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}", "-DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY",
                    "-DCMAKE_CXX_FLAGS=--target=x86_64-pc-linux-gnu"], cwd=app, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, check=True)
    model = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", "../scripts/Trust.lean", "--model"], cwd="core"))

    for name, (body, spec) in SEARCH.items():
        target = ["--target", name]
        case = app / "verification" / name
        cli("start", *target, "--tu", "search.cpp", "--function", name,
            "--contract", name.replace("_", "-"))
        receipt, code = (case / "Imported.lean").read_bytes().split(b"\n", 1)
        assert receipt.startswith(b"-- Theseus source ") and sha256(code).hexdigest() == body, name
        assert sha256((case / "Spec.lean").read_bytes()).hexdigest() == spec, name
        if name == "lower_bound":
            loop = (sdk / "examples/pilots/lower_bound/SearchLoop.lean").read_bytes()
            assert loop.strip() and (case / "Proof.lean").read_bytes().startswith(loop)

        locked = cli("lock", *target)
        digest, boundary = locked["lock"], locked["boundary"]
        assert locked["signature"] == f"{name}(const int *, int, int)"
        assert boundary["profile"] == "semantic" and not boundary["missing"] and not boundary["outside"]
        assert boundary["model"] == model["model"] and boundary["modules"] == model["modules"]
        assert boundary["axioms"] == ["Classical.choice"]
        live = cli("trust", *target, "--expect-lock", digest)
        assert live["status"] == "verified" and not live["goals"] and not live["obligations"]
        fresh = json.loads(subprocess.check_output(
            ["lake", "env", "lean", "--run", "scripts/Trust.lean", case, digest], timeout=420))
        assert fresh["lock"] == live["lock"] == digest
        assert fresh["replay"] == live["trust"]["replay"] == "empty-kernel"
        assert fresh["statement"] == live["trust"]["statement"] == boundary
        assert fresh["translation"] == live["translation"] == locked["translation"]
        assert fresh["proof"] == live["trust"]["proof"]
        assert fresh["proof"]["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
        print(name, json.dumps(fresh), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(sys.argv[1]).resolve(strict=True), Path(work).resolve())
