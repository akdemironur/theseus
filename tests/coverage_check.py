"""Exercise the public coverage checker on a tiny, isolated campaign."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GENERATOR = """running 1 test
ephyra: ok, 10000 tests passed
test result: ok. 1 passed; 0 failed; 0 ignored;
"""
RUN = """running 4 tests
ephyra: ok, 2 tests passed
Lean exact outcome sets 1
Lean coalesced exact sets 3
Lean incomplete node searches 1
Lean rule hits {"finish": 3}
4 UB cases, Lean rule hits {"load": 4}
2 termination cases, Lean rule hits {"throw": 2}
test result: ok. 3 passed; 0 failed; 1 ignored;
"""
FULL = """Audited 1 declarations and 1 C++ proof scripts
frontend: 2 translation checks, 1 low-fuel check, 3 rejection checks passed
CLI passed 1 single-file examples, 1 module example, 2 saved regressions, 3 trace/fuel checks and 4 other probes
Exploration passed 5 CLI checks
""" + GENERATOR + RUN
RECORD = """## Current measurements

3 of 3 fixed-policy rules in 9 transitions. 1 audited results and 1 proof scripts.
1 memory guards, 2 floating-point guards, 3 Lean guards.
2 generated draws across 1 properties plus 1 fixed cases. 3 defined cases.
1 differential exact sets, 3 coalesced exact sets and 1 incomplete node searches.
4 UB and 2 termination checks. 3 passing tests and 1 ignored.
6 checks passed. 1 single-file examples, 2 saved regressions, 3 fuel or trace checks and 4 additional probes.
5 CLI checks.

## Historical measurements

1 audited results. 3 defined cases.

## Measured Step rules

Covered **3 of 3 fixed-policy rules** in **9 transitions**.

Rule | Hits
--- | ---:
finish | 3
load | 4
throw | 2
"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for directory in ("fuzz", "Theseus", "tests"):
            (root / directory).mkdir()
        script = root / "fuzz/coverage.py"
        shutil.copyfile(ROOT / "fuzz/coverage.py", script)
        (root / "Theseus/Semantics.lean").write_text(
            "inductive Step where\n  | finish : Step\n  | load : Step\n  | throw : Step\n"
        )
        record = root / "COVERAGE.md"
        record.write_text(RECORD)
        (root / "tests/Audit.lean").write_text("#print axioms example\n")
        for count, name in enumerate(("memory", "float", "Choices"), start=1):
            (root / "tests" / f"{name}.lean").write_text("#guard true\n" * count)

        def check(log, expected, message=""):
            result = subprocess.run(
                [sys.executable, script, "--check"], input=log, text=True, capture_output=True
            )
            assert result.returncode == expected, (log, result)
            if expected:
                assert "Traceback" not in result.stderr, result
                assert message in result.stderr, result

        check(FULL, 0)
        check(RUN, 0)
        # Matching values from an earlier campaign cannot repair a stale row.
        for metric in ("1 audited results", "3 defined cases"):
            record.write_text(RECORD.replace(metric, "stale", 1))
            check(FULL, 1, metric)
        record.write_text(RECORD)
        check(FULL.replace("Audited 1", "Audited 2"), 1, "Audit.lean")
        check(FULL.replace("1 C++ proof scripts", "2 C++ proof scripts"), 1, "2 proof scripts")
        for metric in ("9 transitions", "3 of 3 fixed-policy rules"):
            record.write_text(RECORD.replace(f"**{metric}**", "**stale**"))
            check(FULL, 1, "Step summary")
        record.write_text(RECORD)
        # An earlier test's finish step cannot pad a changed trace.
        prior = GENERATOR.replace("test result:", 'Lean rule hits {"finish": 1}\ntest result:')
        check(prior + RUN.replace('"finish": 3', '"finish": 2'), 1, "Rule table")
        check(prior + RUN, 0)
        check(FULL.rsplit("test result:", 1)[0], 1)
        check(FULL + "running 1 test\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n", 1)
        for old, new in [
            ("4 UB", "3 UB"), ("2 termination", "3 termination"),
            ("2 tests passed", "1 tests passed"), ("1 low-fuel", "2 low-fuel"),
            ("3 trace/fuel", "2 trace/fuel"), ("4 other probes", "2 other probes"),
            ("sets 1", "sets 2"), ("searches 1", "searches 0"),
            ("coalesced exact sets 3", "coalesced exact sets 1"),
            ("3 passed; 0 failed", "2 passed; 0 failed"), ('"load": 4', '"load": 5'),
        ]:
            assert old in FULL
            check(FULL.replace(old, new), 1)
        (root / "tests/memory.lean").write_text("#guard true\n#guard true\n")
        check(FULL, 1)


if __name__ == "__main__":
    main()
