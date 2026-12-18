"""Regression checks against the complete modeled CLI sets. Never execute gap natively."""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CLI = os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")
EXPECTED = {
    "retry": {"ok 123", "ok 1425"},
    "ordered": {"ok 123"},
    "escape": {"ok 123", "terminate exception escaped cleanup during unwinding"},
    "gap": {"ok 123", "ub tests/fixtures/lifetime/gap.cpp:38:11: destruction outside its lifetime"},
}

for name, outcomes in EXPECTED.items():
    src = f"tests/fixtures/lifetime/{name}.cpp"
    run = subprocess.run([CLI, "--all", src], cwd=ROOT, text=True,
                         capture_output=True, check=True, timeout=30)
    lines = run.stdout.splitlines()
    if lines[:1] != ["complete"] or sorted(lines[1:]) != sorted(outcomes):
        raise AssertionError(f"{src} gave {lines!r}, expected complete {outcomes!r}")

print("Lifetime fixture CLI sets match")
