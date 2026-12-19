"""Check native selections and source proofs in isolation. Only the test driver uses Python."""

import os
from pathlib import Path
from shutil import which
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path("scripts").resolve()))
from axiom_report import check_axioms

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
CLI = which(CLI) or CLI
LIB = Path("examples/library")
FIX = Path("tests/framework")
NAMED = "--declarations"
STALE = "stale translation"


def environment(tmp):
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    tools = tmp / "bin"
    tools.mkdir()
    for name in ("git", "sha256sum", "clang++", *[f"clang++-{v}" for v in range(23, 15, -1)]):
        if path := which(name):
            (tools / name).symlink_to(path)
    env = dict(os.environ, PATH=f"{prefix}/bin{os.pathsep}{tools}", LEAN_PATH=str(tmp))
    if driver := env.get("CLANGXX"):
        env["CLANGXX"] = which(driver) or driver
    assert not any(which(p, path=env["PATH"]) for p in ("python", "python3"))
    return env


def check(cmd, reject=""):
    dest = cmd[3]
    before = dest.read_bytes()
    result = subprocess.run(cmd, capture_output=True, text=True, env=env)
    if result.returncode != int(bool(reject)) or reject not in result.stderr:
        raise AssertionError(f"Expected {reject!r}, got {result}")
    assert before == dest.read_bytes(), cmd


def generate(module, source, *options, named=True):
    dest = tmp / f"{module}.lean"
    cmd = [CLI, "import", source, dest, "--name", f"checks.{module.lower()}", *options]
    if named:
        cmd.append(NAMED)
    subprocess.run([*cmd, "--write"], check=True, env=env)
    check(cmd)
    subprocess.run(["lake", "env", "lean", "--root", tmp, "-o", dest.with_suffix(".olean"), dest],
                   check=True, env=env)
    return cmd


def prove(module):
    src = tmp / f"{module}.lean"
    src.write_bytes((FIX / src.name).read_bytes())
    subprocess.run(["lake", "env", "lean", "-R", tmp, "-o", src.with_suffix(".olean"), src],
                   check=True, env=env)


def audit():
    checks = Path("tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    src = ("import Nested\nimport Allocate\nimport Reading\nimport PointerMethods\nimport Activation\nimport Construction\nimport Output\nimport Order\nimport Lean\nopen Lean Theseus Theseus.Logic\n" +
           traversal + (FIX / "Uses.lean").read_text())
    result = subprocess.run(["lake", "env", "lean", "--stdin"], text=True, input=src,
                            capture_output=True, env=env)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    assert check_axioms(src, result.stdout, "checks") == 28


with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    env = environment(tmp)
    generate("NestedHeader", FIX / "nested.hpp", "--library")
    prove("Nested")
    generate("OrderPost", FIX / "order_post.cpp", named=False)
    generate("OrderSet", FIX / "order_set.cpp", named=False)
    prove("Order")
    generate("Offset", FIX / "offset.hpp", "--library")
    # Relate the launch fixtures to fresh native imports, including locations.
    generate("NativeRef", "examples/reference.cpp", named=False)
    generate("NativePrefix", "tests/fixtures/logic/bump_many_prefix.cpp", named=False)
    writes = """import NativeRef
import NativePrefix
import Theseus.Framework
import Theseus.Logic.Programs
open Theseus Theseus.Framework Theseus.Logic checks

example : nativeref = reference := rfl
example : nativeprefix = bumpManyPrefix := rfl
example (n : Int) (input : Fits n) (room : n < 2147483647) :
    Write nativeref "bump" n (n+1) (n+1) := by
  cpp_enter
  cpp_step
  · guard_target = Fits (n+1)
    cpp_range
  cpp_resume
example (n : Int) (input : Fits n) (room : n < 2147483647) :
    Write nativeprefix "bump" n (n+1) (n+1) := by
  cpp_verify
"""
    lean = ["lake", "env", "lean", "--stdin"]
    subprocess.run(lean, text=True, input=writes, check=True, env=env)
    # Missing premises should survive as Lean goals at their actual sites.
    negatives = writes + """
example (n : Int) (input : Fits n) (room : n < 2147483647) :
    Write nativeref "bump" n (n+1) n := by
  cpp_verify
example (n : Int) (input : Fits n) :
    Write nativeprefix "bump" n (n+1) (n+1) := by
  cpp_verify
"""
    error = subprocess.run(lean, text=True, input=negatives, capture_output=True, env=env)
    assert error.returncode == 1 and error.stdout.count("error: unsolved goals") == 2, error
    assert all(s in error.stdout for s in (
        "examples/reference.cpp:1:38", "⊢ n + 1 = n",
        "tests/fixtures/logic/bump_many_prefix.cpp:1:27", "⊢ Fits (n + 1)")), error

    # Unlabelled output stays byte-identical. Neither mode accepts the other's file.
    ordinary = [CLI, "import", LIB / "award.hpp", Path("Theseus/Library/Tutorial/Library.lean"),
                "--name", "Theseus.Library.Tutorial.library", "--library"]
    check(ordinary)
    check([*ordinary, NAMED], STALE)
    leaf = tmp / "award.hpp"
    leaf.write_bytes((LIB / "award.hpp").read_bytes())
    wrapper = tmp / "award_policy.hpp"
    wrapper.write_text('#include "award.hpp"\n')
    award = generate("Award", wrapper, "--library")
    check(award[:-1], STALE)
    check([*award, "--include", tmp], STALE)
    check([*award, NAMED], "usage:")
    check([*award[:6], NAMED], "usage:")
    leaf.write_bytes(leaf.read_bytes() + b"// transitive change\n")
    check(award, STALE)
    leaf.write_bytes((LIB / leaf.name).read_bytes())
    check(award)
    generate("Queue", LIB / "queue.hpp", "--library")

    for name in ("search.hpp", "search_cursor.cpp", "search_selection.cpp"):
        (tmp / name).write_bytes((LIB / name).read_bytes())
    selector = tmp / "search_selection.cpp"
    search = tmp / "search.hpp"
    options = ["--include", tmp, "--instantiate", selector]
    template = generate("Search", search, "--library", *options)
    cursor = generate("Cursor", tmp / "search_cursor.cpp", "--link", search, *options)
    selector.write_bytes(selector.read_bytes() + b"// selection change\n")
    check(template, STALE)
    check(cursor, STALE)
    selector.write_bytes((LIB / selector.name).read_bytes())
    check(template)
    check(cursor)

    header = tmp / "stamp.hpp"
    caller = tmp / "stamp.cpp"
    header.write_bytes((FIX / header.name).read_bytes())
    caller.write_bytes((FIX / caller.name).read_bytes())
    stamp = generate("Stamp", header, "--library")
    linked = generate("Stamped", caller, "--link", header)
    labels = stamp[3].read_text()
    stamp[3].write_text(labels.replace('"apply"', '"other"', 1))
    check(stamp, STALE)
    stamp[3].write_text(labels)
    check(stamp)

    ambiguity = """import Stamp
import Theseus.Framework.SelectionMode
open Theseus.Framework checks
#check cpp_select% (select stamp_declarations (.method "stationery::Stamp" "apply"))
"""
    error = subprocess.run(lean, text=True, input=ambiguity, capture_output=True, env=env)
    assert error.returncode == 1 and all(s in error.stdout for s in (
        "ambiguous definition apply", "int (int &) const noexcept", "int () const noexcept")), error

    slice_header = tmp / "slice.hpp"
    slice_caller = tmp / "slice.cpp"
    slice_header.write_bytes((FIX / "slice.hpp").read_bytes())
    slice_caller.write_bytes((FIX / "slice.cpp").read_bytes())
    for shifted in (False, True):
        if shifted:
            slice_header.write_text("\n" + slice_header.read_text().replace("length", "n").replace("storage", "p"))
            slice_caller.write_text("\n" + slice_caller.read_text().replace("local", "copy"))
            check(parcel, STALE)
            # Shift both paths through the AST while retaining the same script.
            header.write_text("// extra declaration\ninline int extra(int x) { return x; }\n" +
                              header.read_text().replace("amount", "value"))
            caller.write_text("\n" + caller.read_text().replace("mark", "score"))
            check(stamp, STALE)
            check(linked, STALE)
            stamp = generate("Stamp", header, "--library")
            linked = generate("Stamped", caller, "--link", header)

        parcel = generate("Parcel", slice_caller, "--link", slice_header)
        prove("Allocate")
        prove("Construction")
        omitted = """import Construction
open Theseus Theseus.Logic checks
example : Exec stamped body[1]! before before := by
  cpp_construct
"""
        error = subprocess.run(lean, text=True, input=omitted, capture_output=True, env=env)
        line, = [i for i, text in enumerate(caller.read_text().splitlines(), 1)
                 if "Stamp stamp(" in text]
        assert error.returncode == 1 and error.stdout.count("error:") == 1, error
        assert all(s in error.stdout for s in (
            "unsolved goals", "case install.", "case done.", f"stamp.cpp:{line}:")), error
        generate("SelectMax", FIX / "select_max.hpp", "--library")
        prove("Activation")
        prove("Output")
        generate("PointerHeader", FIX / "cursor.hpp", "--library")
        prove("PointerMethods")
        generate("ReadingHeader", FIX / "thermometer.hpp", "--library")
        generate("Thermometer", FIX / "thermometer.cpp", "--link", FIX / "thermometer.hpp")
        prove("Reading")
        prove("Ownership")
        prove("ListControls")
        prove("RestoreControls")
        prove("UnwindControls")
        prove("IntegralControls")
        prove("MixedControls")
        audit()
        # Compare two snapshots at the same path, changing only the assignment.
        original = header.read_text()
        header.write_text(original.replace("out + delta", "out + delta + 1"))
        check(stamp, STALE)
        check(linked, STALE)
        generate("Changed", caller, "--link", header)
        generate("Edited", header, "--library")
        # The very same script must now get past overload and argument
        # selection to the first wrong store. Keep the concrete witness
        # for the contradiction separate in Declarations.lean.
        edited = (FIX / "Output.lean").read_text().replace("import Stamp", "import Edited")
        edited = edited.replace("stamp_declarations", "edited_declarations")
        edited = edited.replace("Linked stamp p", "Linked edited p")
        error = subprocess.run(lean, text=True, input=edited, capture_output=True, env=env)
        assert error.returncode == 1 and error.stdout.count("error:") == 1, error
        line, = [i for i, text in enumerate(header.read_text().splitlines(), 1)
                 if "return out;" in text]
        assert all(s in error.stdout for s in (
            "unsolved goals", f"stamp.hpp:{line}:", "⊢ n + x + 1 = n + x")), error
        header.write_text(original)
        check(stamp)
        check(linked)
        subprocess.run(["lake", "env", "lean", FIX / "Declarations.lean"], check=True, env=env)
