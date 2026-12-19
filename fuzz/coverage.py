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


def campaign_metrics(run, finished):
    trailer = run.rsplit("Lean rule hits ", 1)[-1]
    result = re.search(
        r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored;", trailer, re.MULTILINE
    )
    if "Lean rule hits " not in run or not result:
        sys.exit("Need a completed passing Rust run to verify coverage")
    draws = [int(n) for n in re.findall(r"^ephyra: ok, (\d+) tests passed", run, re.MULTILINE)]
    generated = sum(draws)
    if not draws or generated > finished:
        sys.exit("Generated draws do not match the completed differential cases")

    def total(pattern):
        return sum(map(int, re.findall(pattern, run, re.MULTILINE)))

    exact = total(r"^Lean exact outcome sets (\d+)$")
    coalesced = total(r"^Lean coalesced exact sets (\d+)$")
    cutoffs = total(r"^Lean incomplete node searches (\d+)$")
    ub = total(r"^(\d+) UB cases, Lean rule hits ")
    termination = total(r"^(\d+) termination cases, Lean rule hits ")
    return [
        f"{generated:,} generated draws across {len(draws)} properties plus {finished - generated:,} fixed cases",
        f"{finished:,} defined cases",
        f"{ub} UB and {termination} termination checks",
        f"{exact:,} differential exact sets",
        f"{coalesced:,} coalesced exact sets",
        f"{cutoffs:,} incomplete node searches",
        f"{result[1]} passing tests and {result[2]} ignored",
    ]


def section(record, heading):
    """Select one current section without including earlier campaigns."""
    pieces = re.split(r"^## " + re.escape(heading) + r"$", record, flags=re.MULTILINE)
    if len(pieces) != 2:
        sys.exit(f"Expected one {heading!r} section in COVERAGE.md")
    return re.split(r"^## ", pieces[1], maxsplit=1, flags=re.MULTILINE)[0]


def verify_record(log, run, table, covered, total, counts):
    """Compare a clean serial campaign with the checked-in measurements."""
    record = (ROOT / "COVERAGE.md").read_text()
    summary = section(record, "Current measurements")
    description, separator, published = section(record, "Measured Step rules").partition("Rule | Hits\n")
    if not separator or published.strip() != table.strip():
        sys.exit("Rule table differs from COVERAGE.md. Run without --check to inspect the counts")
    audits = (ROOT / "tests" / "Audit.lean").read_text()
    theorems = set(re.findall(r"^#print axioms (\S+)", audits, re.MULTILINE))
    # A Cargo-only log has no proof audit. For full logs catch a stale
    # invocation even if the source tree and published inventory agree.
    for count in re.findall(r"^Audited (\d+) declarations\b", log, re.MULTILINE):
        if int(count) != len(theorems):
            sys.exit(f"Log audited {count} declarations but tests/Audit.lean lists {len(theorems)}")
    metrics = [
        f"{covered} of {total} fixed-policy rules",
        f"{counts.total():,} transitions",
        f"{len(theorems):,} audited results",
        *campaign_metrics(run, counts["finish"]),
    ]
    # Validate the prose accompanying the per-rule table independently.
    for metric in metrics[:2]:
        if not re.search(r"(?<![\d,])" + re.escape(metric) + r"\b", description):
            sys.exit(f"Step summary is missing the measured value {metric!r}")
    for scripts in re.findall(r"^Audited \d+ declarations and (\d+) C\+\+ proof scripts$", log, re.M):
        metrics.append(f"{int(scripts):,} proof scripts")
    for suite, label in (("memory", "memory"), ("float", "floating-point"), ("Choices", "Lean")):
        source = (ROOT / "tests" / f"{suite}.lean").read_text()
        guards = len(re.findall(r"^#guard\s", source, re.MULTILINE))
        metrics.append(f"{guards} {label} guards")
    # A full scripts/check.sh log also contains the CLI inventory. Cargo
    # alone emits no such lines, so check them when present.
    for line in log.splitlines():
        if line.startswith("frontend: "):
            checks = sum(map(int, re.findall(r"\b(\d+) ", line)))
            metrics.append(f"{checks} checks passed")
        if line.startswith("CLI passed "):
            metrics += re.findall(r"\d+ (?:single-file examples|saved regressions)", line)
            metrics += [f"{n} fuel or trace checks" for n in re.findall(r"(\d+) trace/fuel checks", line)]
            metrics += [f"{n} additional probes" for n in re.findall(r"(\d+) other probes", line)]
        if line.startswith("Exploration passed "):
            metrics += re.findall(r"\d+ CLI checks", line)
    for metric in metrics:
        if not re.search(r"(?<![\d,])" + re.escape(metric) + r"\b", summary):
            sys.exit(f"COVERAGE.md is missing the measured value {metric!r}")
    print("Trace table, outcome counts and proof inventory match COVERAGE.md")


def summarize(log, check=False):
    if "test result: FAILED" in log:
        sys.exit("Fix or isolate failing properties before measuring coverage")
    # Select the same final Rust run for both draws and rule counts. An
    # earlier run must never supply missing hits in the measured trace.
    run = re.split(r"^running \d+ tests?$", log, flags=re.MULTILINE)[-1]
    counts = Counter()
    for line in run.splitlines():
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
        verify_record(log, run, table, covered, len(fixed), counts)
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
