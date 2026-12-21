"""Check that adding the meter preserves the edited public objects, including local proofs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_whole as reader
import jobcost
from check_whole import CASES, canonical, digest, inventory, parse, prior, read, require, same, src, text, w

CHECKER = w.ranked.SRC / "SamePayload.lean"


def pairs(base, out):
    for arm in ("declaration", "subproof"):
        for case in CASES:
            name = "Measured" + case.name
            before = base / arm / (name + ".olean")
            after = out / arm / before.name
            code = before.with_suffix(".lean")
            prior.buffer(case, arm, text(code), w.proposals(base, case, arm))
            pins, body = text(code).split("import EditInputs\n", 1)
            same(pins + w.wrap("import EditInputs\n" + body), text(after.with_suffix(".lean")), "instrumented source")
            yield arm + case.name, case, before, after


def stamps(base, out):
    rows = {}
    for tag, case, before, after in pairs(base, out):
        rows[tag] = dict(before=digest(before), metered=digest(after), source=digest(before.with_suffix(".lean")),
                         instrumented=digest(after.with_suffix(".lean")))
    return dict(pairs=rows, checker=digest(CHECKER), support=digest(out / "support.json"))


def compare(action, base, out, logs):
    canonical(base)
    canonical(out)
    require(logs.is_absolute() and logs.resolve() == logs and logs.parent.is_dir()
            and not any(logs.is_relative_to(p) for p in (base, out, src.ROOT)), "external comparison directory")
    require(action in ("run", "check"), "unknown action")
    observed = reader.report(base, out)
    pins = stamps(base, out)
    if action == "run":
        logs.mkdir()
        w.trial.write(logs / "inputs.json", w.trial.encode(pins))
    result, elapsed, records = {}, {}, []
    for tag, case, before, after in pairs(base, out):
        args = ["lean", "-j1", "--run", CHECKER, before, after, case.name]
        if action == "run":
            w.trial.job(logs, tag, src.ROOT, args)
        records.append(read(logs / (tag + ".status")))
        cmd, status = jobcost.successful(read(logs / (tag + ".cmd")), records[-1])
        env = observed["records"]["meter"]["ModuleCost"]["env"].copy()
        del env["LEAN_PATH"]
        same(cmd, dict(cwd=str(src.ROOT), args=list(map(str, args)), timeout=240, env=env), "comparator arguments")
        duration = status["elapsedNs"]
        raw = text(logs / (tag + ".stdout"))
        same(text(logs / (tag + ".stderr")), "", "comparator diagnostics")
        same(status, dict(cmd, code=0, elapsedNs=duration, stdout=sha256(raw.encode()).hexdigest(),
                          stderr=sha256(b"").hexdigest()), "comparator receipt")
        summary = parse(raw)
        validate(case, tag, summary)
        result[tag], elapsed[tag] = summary, duration
    jobcost.serial(records)
    inventory(logs, ["inputs.json", *(tag + "." + leaf for tag in result
                                      for leaf in ("cmd", "stdout", "stderr", "status"))])
    same(read(logs / "inputs.json"), pins, "retained inputs")
    same(stamps(base, out), pins, "comparison drift")
    return dict(schema="theseus.edited-body-comparison/1", inputs=pins, results=result, elapsedNs=elapsed,
                acceptance=False)


def validate(case, tag, summary):
    parent, getter = case.roots()
    site = "Observers.site" + case.side
    helpers = int(case.side == "B") if tag == "subproof" + case.name else case.helpers
    names = [parent, getter, site, site + "._proof_1", site + "._proof_2",
             *(f"{parent}._proof_{i + 1}" for i in range(helpers))]
    imports = ["Init", "Init", "EditInputs", "GetterData", "ReceiptProfiles", "Rank" + case.name, "Observers"]
    require(isinstance(summary["names"], list), "declaration inventory")
    same(dict(summary, names=sorted(summary["names"])),
         dict(case=case.name, module="Measured" + case.name, negative=True, imports=imports,
              meter="ModuleCost", names=sorted(names)), "comparison controls or declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "check"))
    for name in ("ranked", "edited", "logs"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.action, args.ranked, args.edited, args.logs), sort_keys=True, indent=2))
