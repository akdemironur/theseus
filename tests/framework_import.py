"""Generate selector fixtures in isolation. Only the test driver uses Python."""

import os
from pathlib import Path
from shutil import which
import subprocess
import tempfile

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


def generate(module, source, *options):
    dest = tmp / f"{module}.lean"
    cmd = [CLI, "import", source, dest, "--name", f"checks.{module.lower()}", *options, NAMED]
    subprocess.run([*cmd, "--write"], check=True, env=env)
    check(cmd)
    subprocess.run(["lake", "env", "lean", "--root", tmp, "-o", dest.with_suffix(".olean"), dest],
                   check=True, env=env)
    return cmd


with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    env = environment(tmp)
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
    error = subprocess.run(["lake", "env", "lean", "--stdin"], text=True, input=ambiguity,
                           capture_output=True, env=env)
    assert error.returncode == 1 and all(s in error.stdout for s in (
        "ambiguous definition apply", "int (int &) const noexcept", "int () const noexcept")), error

    for shifted in (False, True):
        if shifted:
            # Shift both paths through the AST while retaining the same script.
            header.write_text("// extra declaration\ninline int extra(int x) { return x; }\n" +
                              header.read_text().replace("amount", "value"))
            caller.write_text("\n" + caller.read_text().replace("mark", "score"))
            check(stamp, STALE)
            check(linked, STALE)
            stamp = generate("Stamp", header, "--library")
            linked = generate("Stamped", caller, "--link", header)

        # Compare two snapshots at the same path, changing only the assignment.
        original = header.read_text()
        header.write_text(original.replace("out + delta", "out + delta + 1"))
        check(stamp, STALE)
        check(linked, STALE)
        generate("Changed", caller, "--link", header)
        header.write_text(original)
        check(stamp)
        check(linked)
        subprocess.run(["lake", "env", "lean", FIX / "Declarations.lean"], check=True, env=env)
