"""Summarize CLI trace counts in a passing differential test log."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def rules():
    source = ROOT / "Theseus" / "Semantics.lean"
    # Restrict the count to Step. Reaches and helper functions are separate.
    block = source.read_text().split("inductive Step ", 1)[1].split("\n\n", 1)[0]
    constructors = re.findall(r"^  \| (\w+) :(.*)$", block, re.MULTILINE)
    if not constructors:
        sys.exit("No Step constructors found in Theseus/Semantics.lean")
    return {name: "mode = .all" in signature for name, signature in constructors}


def verify_record(log, table, covered, total, counts):
    """Compare a clean serial campaign with the checked-in measurements."""
    # A full check log can also contain a successful generator-only run
    # before the differential run. Its status cannot certify later hits.
    trailer = log.rsplit("Lean rule hits ", 1)[-1]
    if not re.search(r"^test result: ok\. .*? 0 failed;", trailer, re.MULTILINE):
        sys.exit("Need a completed passing Rust run to verify coverage")
    record = (ROOT / "COVERAGE.md").read_text()
    summary, separator, published = record.partition("Rule | Hits\n")
    if not separator or published.strip() != table.strip():
        sys.exit("Rule table differs from COVERAGE.md. Run without --check to inspect the counts")
    exact = sum(map(int, re.findall(r"^Lean exact outcome sets (\d+)$", log, re.MULTILINE)))
    audits = (ROOT / "tests" / "Audit.lean").read_text()
    theorems = set(re.findall(r"^#print axioms (\S+)", audits, re.MULTILINE))
    metrics = [
        f"{covered} of {total} fixed-policy rules",
        f"{counts.total():,} transitions",
        f"{counts['finish']:,} defined cases",
        f"{exact:,} differential exact sets",
        f"{len(theorems):,} audited results",
    ]
    incomplete = sum(map(int, re.findall(r"^Lean incomplete node searches (\d+)$", log, re.MULTILINE)))
    if incomplete or "incomplete node searches" in summary:
        metrics.append(f"{incomplete:,} incomplete node searches")
    # A full scripts/check.sh log also contains the CLI inventory. Cargo
    # alone emits no such lines, so check them when present.
    for line in log.splitlines():
        if line.startswith("CLI passed "):
            metrics += re.findall(r"\d+ (?:single-file examples|saved regressions)", line)
        if line.startswith("Exploration passed "):
            metrics += re.findall(r"\d+ CLI checks", line)
    for metric in metrics:
        if not re.search(r"(?<![\d,])" + re.escape(metric) + r"\b", summary):
            sys.exit(f"COVERAGE.md is missing the measured value {metric!r}")
    print("Trace table, outcome counts and proof inventory match COVERAGE.md")


def summarize(log, check=False):
    if "test result: FAILED" in log:
        sys.exit("Fix or isolate failing properties before measuring coverage")
    counts = Counter()
    for line in log.splitlines():
        if "Lean rule hits " in line:
            counts.update(json.loads(line.split("Lean rule hits ", 1)[1]))
    if not counts:
        sys.exit("Missing Lean rule hits. Run cargo test with --nocapture and capture stderr")
    constructors = rules()
    unexpected = set(counts) - constructors.keys()
    if unexpected:
        sys.exit(f"Unknown rule labels {sorted(unexpected)}")
    fixed = {name for name, alternative in constructors.items() if not alternative}
    alternatives = constructors.keys() - fixed
    covered = len(fixed & counts.keys())
    table = "--- | ---:\n" + "\n".join(f"{name} | {counts[name]}" for name in sorted(constructors))
    if check:
        verify_record(log, table, covered, len(fixed), counts)
        return
    print(f"Fixed policy {covered}/{len(fixed)} rules, {counts.total()} steps")
    print("Uncovered fixed rules", sorted(fixed - counts.keys()))
    print("Alternative rules in the relation", sorted(alternatives))
    print("Rule | Hits")
    print(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=Path, help="serial differential log (default: stdin)")
    parser.add_argument("--check", action="store_true", help="check the published clean-run measurements")
    args = parser.parse_args()
    summarize(args.log.read_text() if args.log else sys.stdin.read(), args.check)
