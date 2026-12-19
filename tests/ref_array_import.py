"""Read-only imports and execution checks for the reference array clients."""
import argparse
import os
from pathlib import Path
import subprocess

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
OUTPUT = Path("Theseus/Library/RefArray")
HEADER = INPUT / "ref_array_instances.hpp"
NS = "Theseus.Library.RefArray"


def check(name, source, write, answer=None):
    dest = OUTPUT / f"{name}.lean"
    mode = ["--library"] if answer is None else ["--link", HEADER]
    base = [*mode, "--include", INPUT]
    cmd = [CLI, "import", source, dest, "--name", f"{NS}.{name.lower()}", *base]
    if write:
        subprocess.run([*cmd, "--write"], check=True)
    original = dest.read_bytes()
    subprocess.run(cmd, check=True)
    assert dest.read_bytes() == original
    if answer is not None:
        args = [CLI, "--all", "--fuel", "3000", "--nodes", "4000000", *base, source]
        assert subprocess.check_output(args, text=True) == f"complete\nok {answer}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check("Library", HEADER, args.write)
    check("Numbers", INPUT / "ref_a.cpp", args.write, 42)
    check("Objects", INPUT / "ref_b.cpp", args.write, 20)
