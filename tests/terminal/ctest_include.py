"""Run a shared query through the installed project include on an untouched CMake app."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def exercise(root, sdk, demo):
    app, build = root / "source tree", root / "build tree"
    app.mkdir()
    for name in ["CMakeLists.txt", "readings.cpp"]:
        shutil.copyfile(demo / "application" / name, app / name)
    # The input application has no testing or compilation database setup.
    cmake_file = app / "CMakeLists.txt"
    cmake_file.write_text(cmake_file.read_text().replace("set(CMAKE_EXPORT_COMPILE_COMMANDS ON)\n", ""))
    assert "CMAKE_EXPORT_COMPILE_COMMANDS" not in cmake_file.read_text()
    # CMake loads the same project include again in this child.
    (app / "nested").mkdir()
    (app / "nested/CMakeLists.txt").write_text("project(Readings LANGUAGES NONE)\n")
    with cmake_file.open("a") as project:
        project.write("\nadd_subdirectory(nested)\n")
    archive = root / "reviewed query.json"
    shutil.copyfile(demo / "readings.query.json", archive)
    digest = (demo / "reviewed.lock").read_text().strip()

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in [archive, *app.rglob("*")]}

    def run(*args, fails=False):
        proc = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=420)
        assert (proc.returncode != 0) == fails, (args, proc.stdout[-3000:], proc.stderr[-1000:])
        return proc.stdout

    before = snapshot()
    compiler = os.environ.get("CLANGXX") or "clang++-22"
    hook = sdk / "lib/cmake/Theseus/TheseusTests.cmake"
    first, second = "inclusive(const int *, int, int)", "strict(const int *, int, int)"
    configure = ["cmake", "-S", app, "-B", build, "-G", "Ninja",
                 f"-DCMAKE_CXX_COMPILER={compiler}", f"-DCMAKE_PROJECT_Readings_INCLUDE={hook}",
                 f"-DTHESEUS_QUERY={archive}", f"-DTHESEUS_LOCK={digest}",
                 f"-DTHESEUS_FUNCTIONS={first};{second}", "-DTHESEUS_TU=readings.cpp",
                 "-DTHESEUS_ENTRY=0"]
    run(*configure)
    assert (build / "compile_commands.json").is_file()
    ctest = ["ctest", "--test-dir", build, "-L", "^theseus$", "--no-tests=error"]
    tests = json.loads(run(*ctest, "--show-only=json-v1"))["tests"]
    expected = [("theseus.query.1.inclusive", first, "verified"),
                ("theseus.query.2.strict", second, "refuted")]
    assert len(tests) == len(expected), tests
    for test, (name, signature, status) in zip(tests, expected):
        assert test["name"] == name, test
        assert test["command"] == [str(sdk / "bin/theseus"), "check-query", "--function", signature,
                                   "--from-query", str(archive), "--expect-lock", digest,
                                   "--tu", str(app / "readings.cpp"), "--compile-commands",
                                   str(build / "compile_commands.json"), "--entry", "0"], test
        props = {p["name"]: p["value"] for p in test["properties"]}
        assert props["WORKING_DIRECTORY"] == str(app), props
        report = run(*ctest, "-R", f"^{re.escape(name)}$", "-V", fails=status == "refuted")
        assert name in report and status in report, report[-3000:]
        assert snapshot() == before
        print(name, status, flush=True)

    for invalid in ["QUERY=", f"QUERY={root / 'missing.json'}", "LOCK=invalid", "ENTRY=-1",
                    "FUNCTIONS=", f"FUNCTIONS={first};{first}", f"FUNCTIONS={first};;{second}",
                    f"FUNCTIONS={first};", f"FUNCTIONS={first};$<CONFIG>"]:
        run(*configure, f"-DTHESEUS_{invalid}", fails=True)
    assert snapshot() == before


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus project include ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True),
                 Path(sys.argv[2]).resolve(strict=True))
