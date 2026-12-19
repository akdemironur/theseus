"""Partition framework overhead by file and first use, independently of comparison scoring."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import os

import framework_cost as cost
from framework_measure import INVENTORY, ROOT, WORD, check, digest, read, strip_comments


def group(path):
    if path == "Theseus/Declarations.lean" or path.startswith("Theseus/Frontend/"):
        return "declarations and import"
    if not path.startswith("Theseus/Framework"):
        return "shared library and logic"
    stem = Path(path).stem
    if stem.startswith(("Parallel", "Critical", "Scheduled")):
        return "concurrency"
    if stem.startswith(("Progress", "Counted", "While", "BranchVC", "CostedWhile", "StableLoop", "Conditions", "Obligations", "VC")):
        return "loop rules and verification conditions"
    if stem.startswith(("Cleanup", "Failed", "Boundary", "Construct", "Destination", "Disposal", "Expired", "GuardedLocal",
                        "Member", "Pair", "Placement", "Publication", "Publish", "Renewal", "Retirement",
                        "Scalar", "Spatial", "Store", "Settle")):
        return "storage and lifetime"
    if stem.startswith(("Select", "Sites", "LabelMode", "Relabel", "Projection", "Reference", "Branch", "RootComparison",
                        "Integral", "Expression", "Order", "Field", "Write", "Route", "Discharge")):
        return "source expressions and control"
    return "operations and clients"


def summarize(directory):
    main, extra = (read(directory / f) for f in ("replacement.json", "supplemental.json"))
    frozen = read(INVENTORY)
    sets = [("matched", cost.expand(main["shared"])),
            ("additional callers", cost.expand(extra["shared"]))]
    paths = [Path("Theseus/Framework.lean"), *Path("Theseus/Framework").rglob("*.lean")]
    sets.append(("outside both", cost.expand([dict(category="shared", path=str(p)) for p in paths])))
    seen = set()
    tokens = {}
    hashes = {}
    modules = {}
    totals = {}
    for usage, entries in sets:
        for key in sorted(entries):
            if key in seen:
                continue
            seen.add(key)
            p, i = key
            if p not in tokens:
                f = Path(p)
                hashes[p] = digest(f)
                for src in (main, extra):
                    check(src["files"].get(p, hashes[p]) == hashes[p], f"stale input {p}")
                clean = strip_comments(f.read_text(), f.suffix)
                tokens[p] = [len(WORD.findall(line)) for line in clean.split("\n")]
            cat = group(p)
            modules.setdefault(p, dict(group=cat, sha256=hashes[p],
                                launch=frozen["files"].get(p), charges={}))
            parts = modules[p]["charges"].setdefault(usage, Counter())
            block = totals.setdefault(usage, {}).setdefault(cat, Counter())
            for count in (parts, block):
                count.update(lines=1, tokens=tokens[p][i-1])
    expected = read(directory / "effort.json")["replacement"]["after"]["infrastructure"]["shared"]
    check(sum(totals["matched"].values(), Counter()) == expected, "different matched overhead")
    return dict(totals=totals, modules=modules)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory.resolve()
    os.chdir(ROOT)
    print(json.dumps(summarize(directory), indent=2, sort_keys=True))
