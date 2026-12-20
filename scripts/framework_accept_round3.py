"""Independent reconstruction of the third selection and its proof classes."""
import json
import re

import framework_history_audit as history_audit
import framework_accept_round2 as prior
import framework_transfer_report as report
from framework_accept_history import check, digest, read, same

ROUND = "transfer/round3"
INITIAL = "c22ee44a83b1f357a88c67b308eb88ae7547d22a2852d9c5bf4d6120e5f1c889"
SELECTION = "55cfcebc12c9fc724cf9879a773fec77cb0b35d373cf26560e56ba90c5d43ddb"
STAGES = ("v3-transfer", "v3-history-audit")
PY = prior.PY
READERS = ["fuzz/examples/transfer3.rs", "tests/framework_transfer_report.py",
           f"{ROUND}/selection.json", f"{ROUND}/initial.json", f"{ROUND}/initial-results.json",
           f"{ROUND}/draws.json"]
READERS += ["scripts/framework_history_audit.py", "tests/framework_history_audit.py"]
READERS += [f"{ROUND}/{s}.py" for s in ("inputs", "attempt", "predictions", "streams", "generators")]
DISCOVERED = (f"{ROUND}/*/oracle.py", f"{ROUND}/providers/**/*")
GENERATED = {
    "array": dict(replayed=6, boundaries=2, candidates=56, sources=8, shapes=7),
    "dynamic": dict(replayed=6, boundaries=2, candidates=52, sources=8, shapes=6),
    "lifetime": dict(replayed=6, boundaries=2, candidates=54, sources=8, shapes=8),
    "paired": dict(replayed=6, boundaries=2, candidates=54, sources=8, shapes=8),
}


def generators(work, gen, replay):
    return prior.generators(work, gen, replay, inventory=GENERATED, point="83712517:5")


def joined(work, source, cli, published):
    same(digest(published), INITIAL, "third published report")
    same(digest(source / ROUND / "selection.json"), SELECTION, "third source selection")
    data = report.validate_first(source, cli, work, version=3)
    same(read(work / "combined.json"), data, "third report")
    same(report.comparable(read(published)), report.comparable(data), "third selection outcomes")
    return data


def transfer(c):
    result = prior.initial_pass(c, ROUND, "current-build", 7, generators, joined,
                                version_args=("--version", "3"))
    data = read(c.out / "combined.json")
    result["automatic_implementations"] = qualified(data)
    same(result["automatic_implementations"], ["array", "dynamic", "lifetime"],
         "fully automatic client families")
    same([result[k] for k in ("open_callers", "automatic", "complete", "groups")],
         [39, 39, 39, 909], "third completion and credit")
    same(result["outcomes"], {"pass": 870, "matched control": 39}, "third group outcomes")
    return result


def qualified(data):
    same([data["round"], data["mode"]], ["v3-initial", "first"], "third trial")
    passed = []
    for family, count in report.ORDERS.items():
        rows = [row for row in data["cases"] if row["family"] == family]
        same(len(rows), count, "all cases in implementation")
        check(all(type(row["automatic"]) is bool and row["automatic"] is row["linked"] for row in rows),
              "uncertified automatic client")
        automatic = sum(row["automatic"] for row in rows)
        same(data["families"][family]["automatic"], automatic, "automatic client total")
        if family != "paired" and automatic == count:
            passed.append(family)
    return passed


def history_clients(c):
    first = c.done["v3-transfer"] / "first"
    one = c.done["v3-round1-assisted"] / "recheck"
    two = c.done["v3-round2-assisted"] / "assisted"
    out = c.out / "post"
    args = [one, two, first, out]
    logs = [c.call(*PY, "scripts/framework_history_audit.py", op, *args) for op in ("run", "check")]
    controls = c.call(*PY, "tests/framework_history_audit.py", *args)
    check(re.search(r"^Ran 13 tests in [0-9.]+s\s+OK\s*\Z", controls.read_text(), re.M),
          "missing post-score controls")
    totals = history_audit.check(out, c.src, c.done["current-build"] / "theseus", one, two, first)
    for log in logs:
        same(json.loads(log.read_text().splitlines()[-1]), totals, "history audit totals")
    return dict(**totals, summary=digest(out / "summary.json"))
