"""Aggregate finished proof campaigns and pair earlier draws by replay point."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from axiom_report import check_axioms


def checked(folder, record):
    after = folder / "after"
    if ("error" in record or record.get("stage") != "complete" or record.get("after") != "pass"
            or not (folder / "Program.lean").is_file()
            or not (after / "Client.olean").is_file() or not (after / "Audit.olean").is_file()
            or json.loads((folder / "manifest.json").read_text()) != record
            or sha256((folder / "case.cpp").read_bytes()).hexdigest() != record["sha256"]):
        raise ValueError(f"incomplete or inconsistent evidence at {folder}")
    check_axioms((after / "Audit.lean").read_text(), (after / "Audit.log").read_text(), "Campaign")
    allowed = record["spec"]["allowed"]
    if (not allowed or record["witnesses"] != len(allowed) or len(record["native"]) != 4
            or not set(record["native"]) <= set(allowed)):
        raise ValueError(f"missing witness or wrong native observations at {folder}")
    if record["case"]["family"] == "fifo":
        schedules = record["spec"]["schedules"]
        small = all(len(worker) == 1 for worker in record["spec"]["inputs"])
        if ([s["size"] for s in schedules] != allowed
                or record["fixed"] != [s["visible"] + "\n" for s in schedules]
                or small != ("exhaustive" in record)
                or (small and record["exhaustive"][:1] != ["complete"])):
            raise ValueError(f"inconsistent FIFO observations at {folder}")
    else:
        outcomes = [f"ok {value}" for value in allowed]
        lines = record["search"].splitlines()
        if (record["search_status"] or record["diagnostics"] or lines[:1] != ["complete"]
                or sorted(lines[1:]) != sorted(outcomes)
                or record["fixed"] not in [v + "\n" for v in outcomes]):
            raise ValueError(f"inconsistent sequential observations at {folder}")


def read(directories):
    rows = {}
    versions = None
    for directory in directories:
        inputs = json.loads((directory / "inputs.json").read_text())
        results = json.loads((directory / "results.json").read_text())
        if not inputs:
            raise ValueError(f"empty campaign in {directory}")
        for i, (item, record) in enumerate(zip(inputs, results, strict=True)):
            kind, point, case = item
            family = case["family"]
            key = family, kind, point
            if key in rows or item != [record["kind"], record["point"], record["case"]]:
                raise ValueError(f"duplicate or mismatched input {key}")
            if versions is not None and versions != record["versions"]:
                raise ValueError(f"mixed campaign versions at {key}")
            versions = record["versions"]
            checked(directory / f"{i:03d}-{family}", record)
            rows[key] = record
    return rows


def totals(label, rows):
    sources = {r["sha256"] for r in rows}
    shapes = {(r["case"]["family"], r["structure"]) for r in rows}
    print(label, len(rows), len(sources), len(shapes),
          sum(r["witnesses"] for r in rows), sum(len(r["controls"]) for r in rows))


def report(current, baseline):
    for key, old in baseline.items():
        fields = ("case", "sha256", "spec", "structure", "fixed", "search", "witnesses")
        if key not in current or any(old[f] != current[key][f] for f in fields):
            raise ValueError(f"unmatched baseline case {key}")
    records = list(current.values())
    print("family cases sources shapes witnesses controls")
    for family in dict.fromkeys(k[0] for k in current):
        totals(family, [r for k, r in current.items() if k[0] == family])
    totals("all", records)
    for kind in ("draw", "edge", "replay"):
        if group := [r for r in records if r["kind"] == kind]:
            totals(kind, group)
    sequential = [r for r in records if "search" in r]
    fifo = [r for r in records if r["case"]["family"] == "fifo"]
    print("native", sum(len(r["native"]) for r in records),
          "header links", sum("header_sha256" in r for r in records))
    print("complete sequential", len(sequential),
          "of which coalesced", sum(r.get("coalesced", False) for r in sequential))
    print("scheduled FIFO paths", sum(len(r["fixed"]) for r in fifo),
          "exhaustive FIFO cases", sum("exhaustive" in r for r in fifo),
          "histories", sum(len(r["exhaustive"]) - 1 for r in fifo if "exhaustive" in r))
    if baseline:
        totals("before", baseline.values())
        totals("after", [current[k] for k in baseline])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("campaigns", type=Path, nargs="+")
    parser.add_argument("--baseline", type=Path, nargs="+", default=[])
    args = parser.parse_args()
    report(read(args.campaigns), read(args.baseline))
