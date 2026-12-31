"""Check a packed query in a second CMake project without creating a Theseus target."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, sdk):
    def run(cwd, *args, fails=False):
        proc = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=420)
        assert (proc.returncode != 0) == fails, (args, proc.stdout[-3000:], proc.stderr[-1000:])
        return proc.stdout

    old, app = root / "reviewed project", root / "new project"
    code = app / "local code"
    code.mkdir(parents=True)
    search = Path(__file__).resolve().parents[2] / "examples/terminal/search"
    old.mkdir()
    for name in ["CMakeLists.txt", "search.cpp"]:
        shutil.copyfile(search / name, old / name)
    compiler = os.environ.get("CLANGXX", "clang++-22")
    cmake = ["cmake", "-S", ".", "-G", "Ninja", f"-DCMAKE_CXX_COMPILER={compiler}"]
    run(old, *cmake, "-B", "build")
    exe = sdk / "bin/theseus"

    def cli(command, *args):
        return json.loads(run(old, exe, command, "--target", "counts", *args, "--json"))

    cli("start", "--function", "count_equal", "--contract", "count-equal")
    digest = cli("lock")["lock"]
    archive = root / "reviewed query.json"
    cli("pack-query", "--expect-lock", digest, "--out", archive)
    packed = archive.read_bytes()
    old.rename(root / "unavailable")

    source = code / "count matches.cpp"
    original = (search / "search.cpp").read_text().replace("count_equal", "hits")
    source.write_text(original)
    (app / "CMakeLists.txt").write_text("""
cmake_minimum_required(VERSION 3.20)
project(Consumer LANGUAGES CXX)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
set(CMAKE_CXX_EXTENSIONS OFF)
add_library(consumer STATIC "local code/count matches.cpp")
target_compile_features(consumer PRIVATE cxx_std_20)
enable_testing()
find_package(Theseus CONFIG REQUIRED)
theseus_check_query(counts FUNCTION "${SIGNATURE}" QUERY "${ARCHIVE}" LOCK "${DIGEST}"
  WORKING_DIRECTORY "local code" TU "count matches.cpp"
  COMPILE_COMMANDS "../build tree/compile_commands.json" ENTRY "${ROW}" ${EXTRA})
""")
    build = app / "build tree"
    signature = "hits(const int *, int, int)"
    configure = [*cmake, "-B", build, f"-DCMAKE_PREFIX_PATH={sdk}", f"-DSIGNATURE={signature}",
                 f"-DARCHIVE=../../{archive.name}", f"-DDIGEST={digest}", "-DROW=0"]
    run(app, *configure)
    ctest = ["ctest", "--test-dir", build, "-L", "^theseus$"]
    test, = json.loads(run(app, *ctest, "--show-only=json-v1"))["tests"]
    assert test["name"] == "theseus.counts"
    assert test["command"] == [str(exe), "check-query", "--function", signature,
                               "--from-query", str(archive), "--expect-lock", digest,
                               "--tu", str(source), "--compile-commands", str(build / "compile_commands.json"),
                               "--entry", "0"], test
    assert {p["name"]: p["value"] for p in test["properties"]}["WORKING_DIRECTORY"] == str(code)

    def check(text, status):
        source.write_text(text)
        report = run(app, *ctest, "-V", fails=status != "verified")
        assert status in report and "theseus.counts" in report, report[-3000:]
        assert source.read_text() == text and archive.read_bytes() == packed
        assert not list(app.rglob(".theseus")) and not list(app.rglob("verification"))
        print("theseus.counts", status, flush=True)

    check(original, "verified")
    check(original.replace("data[i] == key", "data[i] != key"), "refuted")
    for invalid in ["SIGNATURE=", "ARCHIVE=--out", "ARCHIVE=a;b", "DIGEST=invalid",
                    "ROW=", "ROW=-1", "ROW=1.5", "EXTRA=ENTRY;2", "EXTRA=TARGET;old"]:
        run(app, *configure, f"-D{invalid}", fails=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
