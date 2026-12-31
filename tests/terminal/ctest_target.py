"""Verify a semantic search contract through CTest using the installed SDK."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, sdk):
    checks = root / "ci checks"
    checks.mkdir(parents=True)
    fixture = sdk / "examples/terminal/search"
    for name in ["CMakeLists.txt", "search.cpp"]:
        shutil.copyfile(fixture / name, root / name)
    with (root / "CMakeLists.txt").open("a") as cmake:
        cmake.write("""
enable_testing()
find_package(Theseus CONFIG REQUIRED)
add_subdirectory("ci checks")
""")
    (checks / "CMakeLists.txt").write_text("""
if(DEFINED REVIEWED_LOCK)
  if(DEFINED CHECK_ROOT)
    theseus_verify_target(search LOCK "${REVIEWED_LOCK}" WORKING_DIRECTORY "${CHECK_ROOT}" ${EXTRA})
  else()
    theseus_verify_target(search LOCK "${REVIEWED_LOCK}" ${EXTRA})
  endif()
endif()
""")

    def run(*args, fails=False):
        proc = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=420)
        assert (proc.returncode != 0) == fails, (args, proc.stdout[-3000:], proc.stderr[-1000:])
        return proc.stdout

    exe = sdk / "bin/theseus"
    compiler = os.environ.get("CLANGXX", "clang++-22")
    configure = ["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                 f"-DCMAKE_CXX_COMPILER={compiler}", f"-DCMAKE_PREFIX_PATH={sdk}"]
    run(*configure)
    run(exe, "start", "--target", "search", "--function", "lower_bound", "--contract", "lower-bound")
    lock = json.loads(run(exe, "lock", "--target", "search", "--json"))
    assert lock["boundary"]["profile"] == "semantic"
    digest = lock["lock"]
    source = root / "search.cpp"
    original = source.read_text()

    def snapshot():
        files = [root / ".theseus/project.json", root / "CMakeLists.txt", checks / "CMakeLists.txt",
                 *(root / "verification").rglob("*")]
        return {p: p.read_bytes() for p in files if p.is_file()}

    before = snapshot()
    ctest = ["ctest", "--test-dir", "build", "-L", "^theseus$"]

    def registration(directory, expected):
        test, = json.loads(run(*ctest, "--show-only=json-v1"))["tests"]
        assert test["name"] == "theseus.search"
        assert test["command"] == [str(exe), "trust", "--target", "search", "--expect-lock", expected], test
        props = {p["name"]: p["value"] for p in test["properties"]}
        assert props["WORKING_DIRECTORY"] == str(directory), props

    def check(text, status):
        report = run(*ctest, "-V", fails=status != "verified")
        assert "theseus.search" in report and status in report, report[-3000:]
        if status == "verified":
            assert "Contract semantic" in report and digest in report
        assert source.read_text() == text and snapshot() == before
        print("theseus.search", status, flush=True)

    # The default is the project root even when registration is in a subdirectory.
    reviewed = [*configure, f"-DREVIEWED_LOCK={digest}"]
    run(*reviewed)
    registration(root, digest)
    check(original, "verified")
    edited = original.replace("data[mid] < key", "data[mid] <= key")
    assert edited != original
    source.write_text(edited)
    check(edited, "stale")
    source.write_text(original)

    # An explicit path is relative to the directory containing the registration.
    run(*reviewed, "-DCHECK_ROOT=.")
    registration(checks, digest)
    wrong = ("1" if digest[0] == "0" else "0") + digest[1:]
    run(*configure, f"-DREVIEWED_LOCK={wrong}", "-DCHECK_ROOT=..")
    registration(root, wrong)
    check(original, "stale")

    for invalid in ["REVIEWED_LOCK=", "REVIEWED_LOCK=bad", "REVIEWED_LOCK=" + "A" * 64,
                    "CHECK_ROOT=", "CHECK_ROOT=--out", "CHECK_ROOT=$<CONFIG>",
                    "EXTRA=FROM_EXAMPLES", "EXTRA=PROOF;other.lean", f"EXTRA=LOCK;{digest}"]:
        run(*reviewed, "-DCHECK_ROOT=..", "-DEXTRA=", f"-D{invalid}", fails=True)
    assert source.read_text() == original and snapshot() == before


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve() / "search project", Path(sys.argv[1]).resolve(strict=True))
