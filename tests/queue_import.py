"""Check freshness of the two separately translated queue clients and library."""
import os
from pathlib import Path
import subprocess

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
OUTPUT = Path("Theseus/Library/Queue")
HEADER = INPUT / "queue.hpp"
NAMESPACE = "Theseus.Library.Queue"

subprocess.run([CLI, "import", HEADER, OUTPUT / "Library.lean", "--name", NAMESPACE + ".library",
                "--library"], check=True)
for letter, expected in [("A", 0), ("B", 20)]:
    source = INPUT / f"queue_{letter.lower()}.cpp"
    subprocess.run([CLI, "import", source, OUTPUT / f"{letter}.lean", "--name",
                    NAMESPACE + ".client" + letter, "--link", HEADER], check=True)
    result = subprocess.check_output([CLI, "--link", HEADER, source], text=True)
    assert result == f"ok {expected}\n", result
