#!/usr/bin/env python3
"""Review the public Phase 11 probe logs, without executing a prover.

The reviewed first goals are literal Lean pretty prints, in source order.
Changing the formatter needs review too. This checks report content and
source identity only. The Lean site, parent and replay checks are separate.
In particular, a closed probe alone provides no proof or minimality claim.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MANIFEST = HERE / "diagnostics.json"
REVIEW = "92662e44f7da80ec55d412d9b6edea8bb185e366f778a84296dcefb0a4f4d2eb"
PLAN = "verification/deterministic/matrix/plan.json"
MODULES = "AwardSite EraseSite ReverseSite QueueSite GrowthSite UniqueSite TreeSite FailedBody Search Fifo CombinedSite MovedSite".split()
FILES = {name + ".log" for name in MODULES}
SCHEMA = "theseus.vc-diagnostic/1"
ABSENT, MISSING = "no-applicable-rule", "missing-precondition"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path, limit):
    require(path.resolve() == path and path.is_file() and path.stat().st_size <= limit,
            f"missing, indirect or oversized file {path}")
    return path.read_bytes()


def review():
    data = read(MANIFEST, 65536)
    require(sha(data) == REVIEW, "unreviewed diagnostic expectations")
    manifest = json.loads(data)
    cases = manifest["cases"]
    sources = {}
    for name, digest in manifest["pins"].items():
        data = read(ROOT / name, 1024**2)
        require(sha(data) == digest, f"source drift {name}")
        sources[name] = data.decode()
    plan = json.loads(sources[PLAN])
    row, = (r for r in plan["rows"] if r["id"] == "diagnostic-test")
    require(row["phase"] == 11 and row["protocol"] == "ordered" and
            [c["task"] for c in cases] == row["applications"] + ["moved"] and
            [c["module"] for c in cases] == MODULES, "panel order")
    for c in cases:
        name = c["module"]
        src = sources[f"tests/framework/diagnostics/{name}.lean"]
        require(len(c["first"]) == 2 and {k for k, _ in c["first"]} == {ABSENT, MISSING}
                and src.count("#cpp_probe_vc site :") == 3 and "repaired" in c["reports"]
                and re.findall(r"^#print axioms (\w+)$", src, re.M) == c["reports"],
                f"{name} source inventory")
        file, line, col = c["site"].rsplit(":", 2)
        require(sources[file].splitlines()[int(line)-1][int(col)-1:].startswith(c["starts"]),
                f"{name} source location")
    return cases


def logs(folder):
    require(folder.is_dir() and not folder.is_symlink(), "expected a log directory")
    paths = {p.name: p for p in folder.absolute().iterdir()}
    require(paths.keys() == FILES, f"log inventory mismatch {sorted(paths.keys() ^ FILES)}")
    return {name: read(path, 16384) for name, path in paths.items()}


def probe(case, cause, first):
    status = "closed" if cause == "none" else "open"
    row = dict(schema=SCHEMA, site=case["site"], status=status, obligation=status,
               proof="probe", refutation=False, cause=cause, residuals=int(first is not None),
               extraneous=0, first=first, rule=None if cause == ABSENT else case["rule"])
    # Compare the compact wire format, including types, duplicate keys and whitespace.
    return json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def check(cases, raw):
    require(raw.keys() == FILES, "log inventory mismatch")
    rows = []
    for c in cases:
        name = c["module"]
        data = raw[name + ".log"]
        lines = data.split(b"\n")
        require(len(lines) == 4 + len(c["reports"]) and not lines[-1], f"{name} line count or EOF")
        for i, (cause, first) in enumerate([*c["first"], ("none", None)]):
            require(lines[i] == probe(c, cause, first), f"{name} probe {i+1} mismatch ({cause})")
        for i, report in enumerate(c["reports"], 3):
            root = f"Theseus.Tests.Diagnostics.{name}.{report}"
            want = f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(lines[i] == want.encode(), f"{name} axiom report {report}")
        rows.append(dict(task=c["task"], module=name, site=c["site"], rule=c["rule"],
                         first=[dict(cause=k, sha256=sha(v.encode())) for k, v in c["first"]],
                         reports=c["reports"], logSha256=sha(data)))
    return dict(schema="theseus.diagnostic-review/1", probeSchema=SCHEMA, expectations=REVIEW,
                scope="development reports only", panel=rows[:-1], supplement=rows[-1],
                panelCounts=counts(rows[:-1]), totalCounts=counts(rows))


def counts(rows):
    n = len(rows)
    return dict(sites=n, probes=3*n, missingPrecondition=n, noApplicableRule=n, closed=n,
                residuals=2*n, extraneous=0, refutations=0,
                axiomReports=sum(len(r["reports"]) for r in rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(check(review(), logs(args.logs)), indent=2))
    except (OSError, ValueError) as error:
        parser.error(str(error))
