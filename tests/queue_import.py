"""Check freshness of the two separately translated queue clients and library."""
import os
from pathlib import Path
import subprocess
import sys

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
HEADER = INPUT / "queue.hpp"

subprocess.run([sys.executable, "scripts/library_imports.py", "--family", "Queue"], check=True)
for letter, expected in [("A", 0), ("B", 20)]:
    source = INPUT / f"queue_{letter.lower()}.cpp"
    result = subprocess.check_output([CLI, "--link", HEADER, source], text=True)
    assert result == f"ok {expected}\n", result
