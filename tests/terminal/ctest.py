"""Register and run a reviewed query using the installed CMake package."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, sdk):
    search = Path(__file__).resolve().parents[2] / "examples/terminal/search"
    root.mkdir()
    for name in ["CMakeLists.txt", "search.cpp"]:
        shutil.copyfile(search / name, root / name)
    with (root / "CMakeLists.txt").open("a") as cmake:
        cmake.write("""
enable_testing()
find_package(Theseus CONFIG REQUIRED)
if(DEFINED REVIEWED_LOCK)
  if(DEFINED PROPOSAL)
    theseus_check_change(bounds LOCK "${REVIEWED_LOCK}" ${SEARCH_MODE}
                         WORKING_DIRECTORY "${CHECK_ROOT}" PROOF "${PROPOSAL}")
  else()
    theseus_check_change(bounds LOCK "${REVIEWED_LOCK}" FROM_EXAMPLES)
  endif()
endif()
""")

    def run(*args, fails=False):
        proc = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=420)
        assert (proc.returncode != 0) == fails, (args, proc.stdout[-3000:], proc.stderr[-1000:])
        return proc.stdout

    def cli(command, *args):
        return json.loads(run(sdk / "bin/theseus", command, "--target", "bounds", *args, "--json"))

    compiler = os.environ.get("CLANGXX", "clang++-22")
    configure = ["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                 f"-DCMAKE_CXX_COMPILER={compiler}", f"-DCMAKE_PREFIX_PATH={sdk}"]
    run(*configure)
    (root / "cases.json").write_text(json.dumps([dict(xs=[2, 2], key=2, expected=0)]))
    cli("start", "--function", "lower_bound", "--contract", "lower-bound", "--examples", "cases.json")
    digest = cli("lock")["lock"]
    source = root / "search.cpp"
    original = source.read_text()
    proposal = root / "agent workspace" / "draft proof.lean"
    proposal.parent.mkdir()
    proposal.write_text("-- Separate proposal\n" + (root / "verification/bounds/Proof.lean").read_text())

    def snapshot():
        files = [root / ".theseus/project.json", root / "cases.json", root / "CMakeLists.txt", proposal,
                 *(root / "verification/bounds").rglob("*")]
        return {p: p.read_bytes() for p in files if p.is_file()}

    before = snapshot()
    ctest = ["ctest", "--test-dir", "build", "-L", "^theseus$"]

    def check(text, status):
        report = run(*ctest, "-V", fails=status != "verified")
        assert "theseus.bounds" in report and status in report, report[-3000:]
        assert source.read_text() == text and snapshot() == before
        print("theseus.bounds", status, flush=True)

    def registration(directory, *options):
        test, = json.loads(run(*ctest, "--show-only=json-v1"))["tests"]
        assert test["name"] == "theseus.bounds"
        assert test["command"] == [str(sdk / "bin/theseus"), "check-change", "--target", "bounds",
                                   "--expect-lock", digest, *options], test
        props = {p["name"]: p["value"] for p in test["properties"]}
        assert props["WORKING_DIRECTORY"] == str(directory), props

    run(*configure, f"-DREVIEWED_LOCK={digest}", "-DSEARCH_MODE=FROM_EXAMPLES",
        "-DCHECK_ROOT=.", f"-DPROPOSAL={proposal.relative_to(root)}")
    registration(root, "--from-examples", "--proof", str(proposal))
    check(original, "verified")
    run(*configure, "-UPROPOSAL")
    registration(root, "--from-examples")
    edited = original.replace("data[mid] < key", "data[mid] <= key")
    assert edited != original
    source.write_text(edited)
    check(edited, "refuted")

    source.write_text(original)
    run(*configure, "-DREVIEWED_LOCK=" + "f" * 64)
    check(original, "stale")
    run(*configure, "-DREVIEWED_LOCK=invalid", fails=True)

    run(*configure, f"-DREVIEWED_LOCK={digest}", "-DSEARCH_MODE=FROM_BOUNDARIES",
        f"-DCHECK_ROOT={proposal.parent.name}", f"-DPROPOSAL={proposal.name}")
    registration(proposal.parent, "--from-boundaries", "--proof", str(proposal))
    for invalid in ["", "   ", "--out", "a;b.lean", "$<CONFIG>.lean"]:
        run(*configure, f"-DPROPOSAL={invalid}", fails=True)
    run(*configure, f"-DPROPOSAL={proposal.name}", "-DSEARCH_MODE=FROM_EXAMPLES;FROM_BOUNDARIES", fails=True)
    assert source.read_text() == original and snapshot() == before


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve() / "search project", Path(sys.argv[1]).resolve(strict=True))
