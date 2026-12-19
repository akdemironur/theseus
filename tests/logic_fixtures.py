"""Reproduce predictions with the CLI and unnormalized Clang identities.

Only the Theseus model runs. In particular keep order_fault_right.cpp
away from native execution.
"""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CLI = os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")
EXPECTED = {
    "Theseus/Trial/Dial/dial.cpp": ["ok 15"],
    "Theseus/Trial/penalty.cpp": ["ok 27"],
    "Theseus/Trial/Tariff/meter.cpp": ["ok 72"],
    "examples/reference.cpp": ["ok 82"],
    "tests/fixtures/logic/bump_many.cpp": ["ok 42"],
    "tests/fixtures/logic/bump_many_prefix.cpp": ["ok 42"],
    "tests/fixtures/logic/counter.cpp": ["ok 42"],
    "tests/fixtures/logic/restore.cpp": ["ok 79", "ok 83"],
    "examples/order_fault_right.cpp": [
        "ok 42",
        "ub examples/order_fault_right.cpp:8:22: division or remainder by zero",
    ],
}

for src, outcomes in EXPECTED.items():
    run = subprocess.run([CLI, "--all", src], cwd=ROOT, text=True,
                         capture_output=True, check=True, timeout=30)
    lines = run.stdout.splitlines()
    if lines[:1] != ["complete"] or sorted(lines[1:]) != sorted(outcomes):
        raise AssertionError(f"{src} gave {lines!r}, expected complete {outcomes!r}")

print("Logic fixture CLI predictions reproduced")
