#!/usr/bin/env python3
"""Mutate copies of the 12 public logs in memory. Never write into the evidence."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diagnostics as d


def controls(folder):
    cases, original = d.review(), d.logs(folder)
    result = d.check(cases, original)
    d.require(result["panelCounts"] == dict(sites=11, probes=33, missingPrecondition=11,
              noApplicableRule=11, closed=11, residuals=22, extraneous=0, refutations=0,
              axiomReports=16) and result["totalCounts"]["axiomReports"] == 19
              and result["supplement"]["task"] == "moved", "positive panel")
    rejected = []

    def reject(label, raw, reason):
        try:
            d.check(cases, raw)
        except ValueError as error:
            d.require(reason in str(error), f"{label} rejected for wrong reason: {error}")
            rejected.append(label)
            return
        raise AssertionError(f"accepted {label}")

    def change(label, module, index, **fields):
        file = module + ".log"
        lines = original[file].split(b"\n")
        row = json.loads(lines[index])
        row.update(fields)
        lines[index] = json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
        reject(label, original | {file: b"\n".join(lines)}, f"{module} probe {index+1} mismatch")

    change("report:wrong-site", "Fifo", 0, site="examples/library/parallel.cpp:18:20")
    change("report:conflated-cause", "GrowthSite", 0, cause=d.ABSENT)
    change("report:unsupported-as-refutation", "Search", 0, status="unsupported", refutation=True)
    change("report:excess-goals", "TreeSite", 0, residuals=2, extraneous=1)
    change("refutation", "Search", 0, refutation=True)
    change("incomplete", "Search", 0, cause="incomplete-search")
    change("proof-status", "Search", 2, proof="proved")
    change("obligation-status", "Search", 2, obligation="open")
    change("missing-rule-named", "FailedBody", 1, rule="Theseus.Logic.To.raiseInt")
    change("wrong-rule", "Fifo", 2, rule="Theseus.Library.Concurrent.FIFO.gather1")
    change("closed-with-goal", "EraseSite", 2, first="False")
    change("old-site", "MovedSite", 0, site="examples/library/award.hpp:5:10")
    change("old-rule", "MovedSite", 2, rule="Theseus.Tests.Diagnostics.AwardSite.applyRule")
    own = json.loads(original["UniqueSite.log"].splitlines()[1])["first"]
    dst = json.loads(original["CombinedSite.log"].splitlines()[1])["first"]
    change("swapped-ownership", "UniqueSite", 1, first=dst)
    change("swapped-support", "CombinedSite", 1, first=own)
    change("wrong-owner", "CombinedSite", 1, first=dst.replace("dst", "src"))
    change("bad-schema", "ReverseSite", 0, schema="theseus.vc-diagnostic/2")
    change("boolean-count", "AwardSite", 1, residuals=True)
    change("numeric-flag", "AwardSite", 1, refutation=0)
    change("extra-field", "TreeSite", 2, acceptance=True)

    name = "MovedSite.log"
    data = original[name]
    first, second, rest = data.split(b"\n", 2)
    reject("swapped-causes", original | {name: b"\n".join([second, first, rest])}, "probe 1")
    reject("duplicate-key", original | {name: b'{"extraneous":0,' + data[1:]}, "probe 1")
    reject("extra-axiom", original | {name: data.replace(b"Quot.sound", b"sorryAx")}, "axiom report")
    reject("wrong-root", original | {name: data.replace(b".moved'", b".repaired'")}, "axiom report")
    reject("missing-report", original | {name: data.rsplit(b"\n", 2)[0]+b"\n"}, "line count")
    reject("extra-output", original | {name: data + b"warning\n"}, "line count")
    reject("truncated", original | {name: data[:-1]}, "EOF")
    reject("extra-file", original | {"other.log": b""}, "inventory")
    reject("missing-moved", {k: v for k, v in original.items() if k != name}, "inventory")

    read = d.read
    for path in (d.MANIFEST, d.ROOT / "tests/framework/diagnostics/UniqueSite.lean",
                 d.ROOT / "tests/framework/diagnostics/moved.hpp", d.ROOT / d.PLAN):
        with patch.object(d, "read", lambda p, limit: read(p, limit) + (b" " if p == path else b"")):
            try:
                d.review()
            except ValueError as error:
                d.require("unreviewed" in str(error) or "source drift" in str(error), str(error))
                rejected.append("drift-" + path.name)
            else:
                raise AssertionError(f"accepted changed {path}")
    return dict(rejected=len(rejected), controls=rejected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path)
    print(json.dumps(controls(parser.parse_args().logs), indent=2))
