"""Read-only imports and execution checks for the reference array clients."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
HEADER = INPUT / "ref_array_instances.hpp"


def check(source, answer):
    args = [CLI, "--all", "--fuel", "3000", "--nodes", "4000000", "--link", HEADER, "--include", INPUT, source]
    assert subprocess.check_output(args, text=True) == f"complete\nok {answer}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, "scripts/library_imports.py", "--family", "RefArray",
                    *(["--write"] if args.write else [])], check=True)
    check(INPUT / "ref_a.cpp", 42)
    check(INPUT / "ref_b.cpp", 20)
