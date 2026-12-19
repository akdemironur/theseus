"""Check the native IntList linkage and early return with two live lists."""
import os
from pathlib import Path
import subprocess

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
OUTPUT = Path("Theseus/Library/IntList")
HEADER = INPUT / "int_list.hpp"
SOURCE = INPUT / "list.cpp"
NS = "Theseus.Library.IntList"

subprocess.run([CLI, "import", HEADER, OUTPUT / "Library.lean", "--name", NS + ".library",
                "--library"], check=True)
subprocess.run([CLI, "import", SOURCE, OUTPUT / "Program.lean", "--name", NS + ".program",
                "--link", HEADER], check=True)
args = ["--link", HEADER, SOURCE]
assert subprocess.check_output([CLI, "--all", *args], text=True) == "complete\nok 42\n"
run = subprocess.run([CLI, "--allocations", *args], text=True, capture_output=True, check=True)
assert run.stdout == "ok 42\n", run
# A's oldest node is popped first. B is destroyed before A on early return.
events = run.stderr.splitlines()
ids = [e.split()[2] for e in events[:3]]
assert len(set(ids)) == 3 and all(int(i) > 0 for i in ids), run
assert events == [f"allocation {action} {i} single 1"
                  for action in ["acquire", "release"] for i in ids] + ["allocation boundary 0"], run
