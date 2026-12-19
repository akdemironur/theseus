"""Check linked MiniVector imports, rollback order and final disposal."""
import os
from pathlib import Path
import subprocess


CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
OUTPUT = Path("Theseus/Library/Mini")
HEADER = INPUT / "mini_vector.hpp"
SOURCE = INPUT / "vector.cpp"
NS = "Theseus.Library.Mini"

subprocess.run([CLI, "import", HEADER, OUTPUT / "Library.lean", "--name", NS + ".library",
                "--library"], check=True)
subprocess.run([CLI, "import", SOURCE, OUTPUT / "Program.lean", "--name", NS + ".program",
                "--link", HEADER], check=True)
run = subprocess.run([CLI, "--allocations", "--link", HEADER, SOURCE], text=True,
                     capture_output=True, check=True)
assert run.stdout == "ok 42\n", run
events = iter(run.stderr.splitlines())
acquired = set()


def build(capacity, count):
    """A table and the successfully constructed part of its prefix."""
    group = []
    for kind, extent in [("array", capacity)] + [("single", 1)] * count:
        tag, op, block, observed, length = next(events).split()
        assert (tag, op, observed, int(length)) == ("allocation", "acquire", kind, extent), run
        assert int(block) > 0 and block not in acquired, run
        acquired.add(block)
        group.append((block, kind, extent))
    return group


def destroy(group):
    for block, kind, extent in reversed(group):
        assert next(events) == f"allocation release {block} {kind} {extent}", run


first = build(1, 1)
old = build(2, 2)
destroy(first)
# One completed copy, then one completed placeholder. Both temporary
# vectors roll back before another push reads the original first element.
destroy(build(5, 1))
destroy(build(5, 1))
grown = build(4, 3)
destroy(old)
moved = build(6, 3)
destroy(grown)
destroy(moved)
assert list(events) == ["allocation boundary 0"], run

# The independent history client also grows after clearing both elements.
source = INPUT / "history.cpp"
subprocess.run([CLI, "import", source, OUTPUT / "HistoryProgram.lean",
                "--name", NS + ".historyProgram", "--link", HEADER], check=True)
run = subprocess.run([CLI, "--allocations", "--link", HEADER, source], text=True,
                     capture_output=True, check=True)
assert run.stdout == "ok 19\n", run
events = iter(run.stderr.splitlines())
acquired = set()
first = build(1, 1)
old = build(2, 2)
destroy(first)
grown = build(7, 2)
destroy(old)
# The rejected move to 1048577 must leave the grown table untouched.
moved = build(12, 2)
destroy(grown)
destroy(moved[1:])
empty = build(19, 0)
destroy(moved[:1])
destroy(empty)
assert list(events) == ["allocation boundary 0"], run
