"""Run existing proof paths on the inputs frozen before framework development."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from proof_campaign import ROOT, checked, draws
from source_views import setup, digest, run, write
import array_clients
import automatic_owner
import borrowed_clients
import circular_clients
import history_clients

FAMILIES = ("queue", "ring", "unique", "list", "history", "mini", "dynamic", "refarray")


def inputs(case, key):
    return dict(case=asdict(case), point=key, source=digest(case.render("source")),
                spec=spec_hash(case.spec()), structure=digest(case.structure()))


def artifacts(directory):
    return {p.name: sha256(p.read_bytes()).hexdigest()
            for p in directory.iterdir()
            if p.is_file() and not p.is_symlink() and p.name != "selection.json"}


def trial(directory, case, key, base, controls):
    family = case.family
    result = inputs(case, key)
    start = monotonic()
    try:
        if family in ("dynamic", "refarray"):
            record = array_clients.exercise(directory, case, controls)
        elif family == "queue":
            record = borrowed_clients.check(directory, case, key)
        elif family == "ring":
            record = circular_clients.check(directory, case, key, False)
        elif family in ("unique", "list"):
            automatic_owner.exercise(directory, "selected", key, case, "original")
            record = json.loads((directory / "result.json").read_text())
        else:
            history_clients.trial(directory, case, False, controls, base, original=True)
            record = json.loads((directory / "record.json").read_text())
        if record["stage"] not in ("complete", "pass"):
            raise ValueError(f'{record["stage"]} {record.get("error", "")}')
        if digest((directory / "case.cpp").read_text()) != result["source"]:
            raise ValueError("changed C++ input")
        # History independently exposes a derived slot allowance in its audit.
        spec = dict(record["spec"])
        if family == "history":
            del spec["room"]
        if spec_hash(spec) != result["spec"]:
            raise ValueError("changed oracle")
        roots = sorted(p.stem for p in directory.glob("*.olean"))
        if not {"Program", "Witness"} <= set(roots) or len(roots) < 5:
            raise ValueError(f"incomplete proof outputs {roots}")
        run(ROOT, result, "replay", "lake", "env", "leanchecker", *roots,
            env=dict(os.environ, LEAN_PATH=str(directory)))
        result.update(roots=roots, stage="pass", automatic_client=family not in ("mini", "dynamic", "refarray"),
                      native=record["native"], nodes=record["nodes"], fuel=record["fuel"],
                      search=record["search"], coalesced=record["coalesced"])
    except Exception as err:
        result.update(stage="failed", error=str(err), automatic_client=False)
    result["artifacts"] = artifacts(directory)
    result["wall_s"] = monotonic() - start
    write(directory / "selection.json", result)
    print(family, key, result["stage"], result.get("error", "")[:400], flush=True)
    return result["stage"] == "pass"


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("family", nargs="*", help=", ".join(FAMILIES))
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--frozen", action="store_true")
    group.add_argument("--direct", action="store_true")
    cli.add_argument("--point")
    args = cli.parse_args()
    if args.point and not args.frozen:
        cli.error("--point selects one row per frozen family")
    families = args.family or FAMILIES
    if not set(families) <= set(FAMILIES) or len(set(families)) != len(families):
        cli.error("unknown or duplicate family")
    work = Path(mkdtemp(prefix="theseus-selected-")).resolve()
    print(work, flush=True)
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    setup(work)
    cases = []
    for family in families:
        cases.extend(frozen(family, args.point) if args.frozen else
                     [(case, key) for _, key, case in draws(family)])
    if not cases:
        cli.error("empty selection")
    base = checked("lake", "env", "printenv", "LEAN_PATH").strip()
    output = dict(selection=vars(args), planned=[inputs(*row) for row in cases], passed=[], failed=[],
                  settings={k: v for k, v in os.environ.items() if k in
                            ("EPHYRA_REPLAY", "EPHYRA_TESTS", "EPHYRA_SEED")})
    write(work / "summary.json", output)
    for i, (case, key) in enumerate(cases):
        name = f"{i:03d}-{case.family}"
        ok = trial(work / name, case, key, base, i == 0 or key.endswith(":0"))
        output["passed" if ok else "failed"].append(name)
        write(work / "summary.json", output)
    if output["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
