"""Check native import freshness and array reclamation at a live boundary."""
import os
from pathlib import Path
import subprocess

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
MODELS = Path("Theseus/Library/Dynamic")


def fresh(source, module, name, *options):
    subprocess.run([CLI, "import", INPUT / source, MODELS / f"{module}.lean",
                    "--name", f"Theseus.Library.Dynamic.{name}", *options], check=True)


def check(source, expected, count, *options):
    def run(*flags):
        return subprocess.run([CLI, *flags, *options, INPUT / source],
                              capture_output=True, text=True, check=True)

    all_paths = run("--all")
    assert all_paths.stdout == f"complete\nok {expected}\n", all_paths
    observed = run("--allocations")
    assert observed.stdout == f"ok {expected}\n", observed
    first, last, boundary = observed.stderr.splitlines()
    prefix, action, block, kind, size = first.split()
    assert (prefix, action, kind, size) == ("allocation", "acquire", "array", str(count))
    assert int(block) > 0 and last == f"allocation release {block} array {count}"
    assert boundary == "allocation boundary 0"


link = ["--link", INPUT / "reverse.hpp"]
fresh("reverse.hpp", "Library", "library", "--library")
fresh("dynamic_reverse.cpp", "Program", "program", *link)
check("dynamic_reverse.cpp", 30, 5, *link)
fresh("array_rollback.cpp", "RollbackProgram", "rollbackProgram")
check("array_rollback.cpp", 17, 4)
