"""Check identical replays and separately billed provider corrections of the second selection."""
from argparse import ArgumentParser
from pathlib import Path

import framework_accept_history as H
import framework_accept_round1 as R
import framework_transfer_report as T
from framework_accept_history import E, check, digest, read, same

ROUND = T.ROUND
CHANGED = {"array": {"ArrayObserve"}, "dynamic": {"DynamicBranch", "DynamicRecord"},
           "paired": {"ArrayObserve"}, "lifetime": set()}
STATUSES = {"recheck": {"pass": 694, "matched control": 39, "unclassified failure": 29, "blocked": 146},
            "assisted": {"pass": 869, "matched control": 39}}


def inputs(work, src, expected, mode):
    # Validate the original against its published plan, regardless of whether
    # the previous run used the current engine.
    old = E.attempt_keys(work / "attempt")
    doc = src / ROUND
    identifier = H.readers()[0].identifier
    keys = ("sources", "proofs", "groups")
    same({k: identifier(old[k]) for k in keys}, read(doc / "initial.json"), "original proof plan")
    same(old["previous"], None, "original receipt")
    same(read(work / "first/inputs.json")["attempt"], old, "original plan")
    same(E.attempt_keys(work / "first/archive"), old, "archived plan")
    frozen = work / "frozen"
    same(E.manifest(frozen / "sources"), old["sources"], "frozen source bytes")
    same(read(frozen / "freeze.json"), old["sources"], "selection")
    cases = {c["id"]: c for c in read(frozen / "sources/cases.json")["cases"]}
    if mode == "recheck":
        return cases, old
    check(mode == "assisted", "unknown trial")
    new = E.attempt_keys(work / "assisted-attempt")
    same(new["previous"], R.receipt(work / "first"), "first receipt")
    same(new["engine"], E.engine_id(expected), "assisted engine")
    same({k: identifier(new[k]) for k in keys}, read(doc / "assisted.json"), "assisted plan")
    same(E.files(work / "assisted-proofs"), new["proofs"], "materialized assistance")
    same(new["sources"], old["sources"], "programs, specifications and controls")
    same(new["groups"], old["groups"], "declarations, classes and dependencies")
    same(sorted(new["proofs"]), sorted(old["proofs"]), "file inventory")
    changed = sorted(k for k, v in old["proofs"].items() if new["proofs"][k] != v)
    same(changed, sorted(key + "/" + mod + ".lean" for key, c in cases.items() for mod in CHANGED[c["family"]]),
         "files receiving assistance")
    return cases, new


def validate(work, src, cli, mode):
    expected = H.engine(src, cli)
    cases, plan = inputs(work, src, expected, mode)
    folder = work / mode
    stored = read(folder / "inputs.json")
    same(stored["attempt"], plan, "attempt")
    same(stored["recheck"], R.receipt(work/"first") if mode == "recheck" else None, "recheck receipt")
    proof = H.evaluate(folder, src, cli, expected=expected)
    same([proof["mode"], proof["round"], proof["outcomes"]], [mode, "v2-initial", STATUSES[mode]],
         "second rerun")
    same(read(work / "observed/frozen/engine.json"), expected, "observation engine")
    same(read(work / "observed/frozen/freeze.json"), plan["sources"], "observation sources")
    native = H.observed(work / "observed", expected, trial="v2-initial")
    data = T.summarize(src, work, cases, plan, proof, native, mode, T.FIRST_ROLES)
    totals = data["summary"]
    same([totals["open"], totals["complete"], totals["automatic"]],
         [39, 10 if mode == "recheck" else 39, 0], "second rerun outcomes")
    return data


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=STATUSES)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--compare", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    report = validate(args.work.resolve(), E.ROOT, E.CLI, args.mode)
    if not args.check:
        check(not args.output.exists(), "use a new result file")
        E.write(args.output, report)
    same(read(args.output), report, "regenerated report")
    if args.compare:
        same(T.comparable(read(args.compare)), T.comparable(report), "published results")
    print(args.mode, report["summary"]["open"], report["summary"]["complete"], report["summary"]["automatic"])


if __name__ == "__main__":
    main()
