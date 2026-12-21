"""Mutation tests on the new command records. All mutations stay in memory."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import compare_whole as bodies
from check_whole import CASES, PREFIX, audit, measure, parse, require, same, text, w


def exercise(base, out, logs):
    matched = bodies.compare("check", base, out, logs)["results"]
    rejected = []

    def reject(name, f, reason):
        try:
            f()
        except ValueError as exc:
            require(reason in str(exc), f"unexpected failure for {name}: {exc}")
            rejected.append(name)
            return
        raise AssertionError("accepted " + name)

    for arm in w.ARMS:
        for case in CASES:
            tag = arm + case.name
            mod = "Measured" + case.name
            code = (out / arm / (mod + ".lean")).read_bytes()
            raw = text(out / (arm + "-logs") / (mod + ".stdout"))
            result = measure(case, arm, code, raw)
            lines = raw.splitlines()
            i, = [n for n, line in enumerate(lines) if PREFIX + "declaration" in line]
            site = parse(lines[i])

            def change(label, reason, **delta):
                altered = lines.copy()
                altered[i] = json.dumps(dict(site, **delta))
                reject(tag + "/" + label, lambda: measure(case, arm, code, "\n".join(altered)), reason)

            for key in ("raw", "checking", "elaboration", "atByte", "endByte"):
                change(key, "command accounting", **{key: site[key] + 1})
            change("wrong-kind", "command accounting", kind=PREFIX + "open")
            change("skipped-helper", "site kernel coverage", intervals=site["intervals"][1:])
            change("helper-order", "kernel order", intervals=site["intervals"][::-1])
            change("wrong-label", "command accounting", kernelLabels=site["kernelLabels"][::-1])
            change("bool", "command interval", start=True)
            # Duplicate a covered span without changing its duration or location.
            shift = site["start"] - parse(lines[i-1])["start"]
            shifted = [{k: v - shift for k, v in span.items()} for span in site["intervals"]]
            change("overlap", "command overlap", start=site["start"] - shift, stop=site["stop"] - shift,
                   intervals=shifted)
            reject(tag + "/missing-wrapper",
                   lambda: measure(case, arm, code.replace(b"cost_cmd def", b"def"), raw), "unmeasured")
            reject(tag + "/extra-record", lambda: measure(case, arm, code, raw + lines[0]), "unclaimed")
            reject(tag + "/wrong-axioms", lambda: measure(case, arm, code, raw.replace("propext", "sorryAx")),
                   "axiom coverage" if arm == "direct" else "command assumptions")
            row = matched[tag]
            for field, wrong in [("negative", 1), ("imports", row["imports"][1:]), ("meter", "Other"),
                                 ("names", [row["names"][0], *row["names"][:-1]])]:
                reject(tag + "/" + field, lambda: bodies.validate(case, tag, dict(row, **{field: wrong})),
                       "comparison controls")
            same(measure(case, arm, code, raw), result, "changed measurement")
    for mod in ["RankAudit", "Retained", "GetterAudit"]:
        report = text(out / "subproof-logs" / (mod + ".stdout"))
        reject("audit/" + mod, lambda: audit(mod, "\n".join(report.splitlines()[1:])),
               {"RankAudit": "rank evidence", "Retained": "retained application", "GetterAudit": "getter evidence"}[mod])
    # Cross two valid files or lose one of the two command-counter controls.
    # The object digests come from the real files, not the command logs.
    pins = bodies.stamps(base, out, logs)
    for case in CASES:
        name = case.name
        tag = "direct" + name
        for key in ("before", "metered"):
            rows = pins["pairs"].copy()
            rows[tag] = dict(rows[tag], **{key: rows["declaration" + name][key]})
            reject(tag + "/cross-" + key,
                   lambda: bodies.check_inputs(dict(pins, pairs=rows), base, out, logs), "retained inputs")
        rows = pins["pairs"].copy()
        del rows[tag]
        reject(tag + "/missing-pair",
               lambda: bodies.check_inputs(dict(pins, pairs=rows), base, out, logs), "retained inputs")
        raw = text(logs / "plain-logs" / ("Measured" + name + ".stdout"))
        reject(tag + "/plain-axioms", lambda: bodies.direct_output(case, raw.replace("propext", "sorryAx")),
               "axiom coverage")
        reject(tag + "/missing-replay", lambda: bodies.direct_output(None, "replaying Measured" + name),
               "direct replay")
        stock = matched["stock" + name]
        reject(tag + "/extra-scope", lambda: bodies.validate(case, tag, stock), "comparison controls")
        reject(tag + "/missing-scope", lambda: bodies.validate(case, "stock" + name, matched[tag]),
               "stock scope inventory")
        reject(tag + "/stock-part", lambda: bodies.validate(case, "stock" + name, dict(stock, binderScopes=[])),
               "comparison controls")
        raw = text(logs / "stock-logs" / ("Measured" + name + ".stdout"))
        reject(tag + "/stock-axioms", lambda: bodies.direct_output(case, raw.replace("propext", "sorryAx"), True),
               "stock assumptions")
        reject(tag + "/stock-trace", lambda: bodies.direct_output(case, raw.replace("attempts", "other"), True),
               "stock search")
    reject("direct/duplicate-replay",
           lambda: bodies.direct_output(None, "replaying MeasuredCount\n" * 2), "direct replay")
    same(len(set(rejected)), 132, "distinct mutation count")
    return dict(rejected=rejected, count=len(rejected))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("ranked", "edited", "logs"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    print(json.dumps(exercise(args.ranked, args.edited, args.logs), sort_keys=True, indent=2))
