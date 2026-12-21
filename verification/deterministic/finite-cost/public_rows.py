"""Relate the PublicEntry proof inspections to the native stack and the source comparison."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COMMON = ["LiveCalls", "LiveInstall", "ProviderRows"]
ADDED = ["PublicCalls", "PublicInstall", "StackFinal", "StackResultAudit"]
ASSUMPTIONS = ["StackCase.caller", "BitStack.operations", "StackCase.linked",
               "Theseus.Framework.Finite.onlyWitnessed", "StackCase.classified", "BitStack.witness"]


def expected(native, entry, body):
    # open.py validates the pinned translation and its projected statement.
    # public_cost checks that the new projection has exactly the same body.
    comparison = runpy.run_path(str(HERE / "public_cost.py"))["report"](native, entry, body)
    reader = runpy.run_path(str(HERE / "rows.py"))
    streams, trace = reader["expected"](native, entry)
    projections = comparison["projection"]
    if trace["entry"] != projections["OpenEntry"]["sha256"]:
        raise ValueError("mixed comparison entry")
    streams["client"][-1] = "StackCase.caller checked 9 public calls through Resume.finish and Finish.ret"
    streams["linked"][0] = "StackCase.linked checked the live caller, provider, projections, sequences and safety"
    streams["replay"] = sorted("replaying " + name for name in COMMON + ADDED)
    streams["outcome"] = [
        f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in ASSUMPTIONS
    ] + ["StackCase.classified checked the installed main proof and independent execution witness",
         "rejected same-type certificate and witness proxies with dead references"]
    trace.update(entry=projections["StackBody"]["sha256"], scope="StackCase public proof structure")
    return streams, dict(trace=trace, comparison=comparison, acceptance=False), reader["check"]


def report(native, entry, body, logs):
    streams, result, check = expected(native, entry, body)
    if set(logs) != set(streams):
        raise ValueError("missing or unexpected log")
    for name, lines in streams.items():
        check(name, logs[name], lines)
    root = ROOT / "tests/framework"
    files = [root / "finite-rows" / (name + ".lean") for name in COMMON]
    files.extend(root / "stack-entry" / (name + ".lean") for name in ADDED)
    hashes = {str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest() for f in files}
    return dict(result, sources=hashes, logs={k: sha256(v).hexdigest() for k, v in logs.items()})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    names = ["provider", "client", "linked", "outcome", "replay"]
    for name in ["native", "entry", "body", *names]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    logs = {n: getattr(args, n).read_bytes() for n in names}
    print(json.dumps(report(args.native, args.entry, args.body, logs), indent=2, sort_keys=True))
