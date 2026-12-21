"""Mutation controls for the package occurrence reader. All edits stay in memory."""
import argparse
from collections import Counter
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import occurrences as o
from check import encoded, need, parse, read, same


def exercise(ref, data):
    report = o.verify(data, ref)
    modules = data["modules"]
    rows = [row for m in modules for row in m["constants"]]
    checks = [r for r in rows if r["check"] == "duplicate-checked"]
    need(checks and len(checks) == report["duplicateChecks"], "missing duplicate checks")
    same([report["moduleAcknowledgements"], report["occurrences"], report["ordinaryCredits"]],
         [len(ref["order"]), len(rows), 0], "positive controls")
    same(Counter(r["disposition"] for r in rows), report["dispositions"], "dispositions")
    same(len(report["skippedOccurrences"]),
         sum(r["disposition"].startswith("skip-") for r in rows), "skip accounting")
    rejected = []

    def reject(label, record, **changes):
        with patch.dict(record, changes):
            try:
                o.verify(data, ref)
            except ValueError as exc:
                rejected.append([label, str(exc)])
                return
        raise AssertionError(f"accepted {label}")

    try:
        parse('{"modules":[],"modules":[]}', "fixture")
    except ValueError:
        rejected.append(["duplicate-key", "duplicate JSON field"])
    else:
        raise AssertionError("accepted duplicate key")
    reject("wrong-schema", data, schema="old")
    reject("stale-build", data, output=data["output"] + "-old")
    reject("credit", data, ordinaryCredits=1)
    reject("boolean-credit", data, ordinaryCredits=False)
    reject("omitted-module", data, modules=modules[:-1])
    reject("duplicate-module", data, modules=modules[:-1] + [modules[0]])
    reject("wrong-order", data, modules=modules[::-1])
    src = next(m for m in modules if len(m["constants"]) >= 2)
    reject("changed-hash", src, sha256="0"*64)
    reject("wrong-path", src, file=src["file"] + ".old")
    reject("missing-import", src, imports=src["imports"][1:])
    reject("short-module", src, constants=src["constants"][:-1])
    reject("empty-module", src, constants=[], numConstants=0)
    reject("invented-role", src, role="witness")
    reject("repeated-index", src["constants"][1], index=0)
    reject("boolean-index", src["constants"][0], index=False)
    reject("local-alias", src["constants"][1], name=src["constants"][0]["name"])
    reject("unknown-payload", src["constants"][0], newCredit=1)
    name = next(iter(ref["claims"]))
    root = next(r for r in rows if r["name"] == name)
    reject("lost-claim", root, name=name + "_stale")
    reject("wrong-kind", root, kind="definition")
    reject("missing-value", root, hasValue=False)
    reject("unsafe-claim", root, unsafe=True, disposition="skip-unsafe")
    reject("partial-theorem", root, partial=True, disposition="skip-partial")
    reject("false-native-skip", src["constants"][0], partial=True, disposition="skip-partial")
    reject("wrong-role", ref["claims"], **{name: "PackageAudit"})
    dup = checks[0]
    reject("unreported-duplicate", dup, check="metadata")
    reject("removed-owner", dup, owners=dup["owners"][:-1])
    reject("repeated-owner", dup, owners=dup["owners"]*2)
    reject("changed-origin", dup, originIndex=dup["originIndex"]+1)
    reject("payload-shadow", dup, identical=not dup["identical"])
    reject("lost-winner", dup, matches=dup["matches"][:-1])
    reject("false-skip", dup, disposition="submit" if dup["prior"] else "skip-duplicate")
    reject("wrong-prior", dup, prior="Unrelated", disposition="skip-duplicate")
    reject("incomplete-audit", ref, duplicates=ref["duplicates"][:-1])
    return dict(target=ref["target"], controls=rejected, total=len(rejected))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=o.c.GROUPS)
    parser.add_argument("output", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(encoded(exercise(o.reference(args.target, args.output), read(args.report))).decode())
