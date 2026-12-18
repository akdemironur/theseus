"""Summarize CLI trace counts in a passing differential test log."""

from collections import Counter
import json
from pathlib import Path
import re
import sys


def rules():
    source = Path(__file__).resolve().parents[1] / "Theseus" / "Semantics.lean"
    # Restrict the count to Step. Reaches and helper functions are separate.
    block = source.read_text().split("inductive Step ", 1)[1].split("\n\n", 1)[0]
    constructors = re.findall(r"^  \| (\w+) :(.*)$", block, re.MULTILINE)
    if not constructors:
        sys.exit("No Step constructors found in Theseus/Semantics.lean")
    return {name: "mode = .all" in signature for name, signature in constructors}


def summarize(log):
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
    print(f"Fixed policy {len(fixed & counts.keys())}/{len(fixed)} rules, {counts.total()} steps")
    print("Uncovered fixed rules", sorted(fixed - counts.keys()))
    print("Alternative rules in the relation", sorted(alternatives))
    print("Rule | Hits\n--- | ---:")
    for name in sorted(constructors):
        print(f"{name} | {counts[name]}")


if __name__ == "__main__":
    summarize(Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else sys.stdin.read())
