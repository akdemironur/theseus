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


CONTROLS = {"direct": "plain", "stock": "stock"}


def control_source(case, arm):
    direct = w.plain(case, "direct")
    require(direct.count("cost_theorem ") == 2, "two direct theorems")
    return direct if arm == "direct" else direct.replace("cost_theorem ", "theorem ")


def pairs(base, out, logs):
    for arm in (*w.ARMS, "stock"):
        for case in CASES:
            name = "Measured" + case.name
            before = (logs / CONTROLS[arm] if arm in CONTROLS else base / arm) / (name + ".olean")
            after = out / ("direct" if arm in CONTROLS else arm) / before.name
            code = text(before.with_suffix(".lean"))
            if arm in CONTROLS:
                same(code, control_source(case, arm), "unwrapped direct source")
                code = w.plain(case, "direct")
            else:
                prior.buffer(case, arm, code, w.proposals(base, case, arm))
            pins, body = code.split("import EditInputs\n", 1)
            same(pins + w.wrap("import EditInputs\n" + body), text(after.with_suffix(".lean")), "instrumented source")
            yield arm + case.name, case, before, after


def stamps(base, out, logs):
    rows = {}
    for tag, case, before, after in pairs(base, out, logs):
        rows[tag] = dict(before=digest(before), metered=digest(after), source=digest(before.with_suffix(".lean")),
                         instrumented=digest(after.with_suffix(".lean")))
    return dict(pairs=rows, checker=digest(CHECKER), support=digest(out / "support.json"))


def check_inputs(retained, base, out, logs):
    same(retained, stamps(base, out, logs), "retained inputs")


def direct_jobs(base, target):
    shared = base / "support"
    for case in CASES:
        module = "Measured" + case.name
        yield module, w.compile_args(target, module), str(shared), case
    yield "replay", ["leanchecker", "-v", *src.NAMES], w.search(target, shared), None


def direct_output(case, raw, stock=False):
    if case is None:
        same(sorted(raw.splitlines()), sorted("replaying " + n for n in src.NAMES), "direct replay")
    elif stock:
        lines = raw.splitlines()
        same(len(lines), 3, "stock command count")
        same(parse(lines[0]), dict(schema="theseus.choices/1", ordinals=case.ordinals,
                                   attempts=list(case.rules) * len(case.ordinals)), "stock search")
        same(lines[1:], [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                         for n in case.roots()], "stock assumptions")
    else:
        reader.c.records(raw, case, "resolve")


def compare(action, base, out, logs):
    canonical(base)
    canonical(out)
    require(logs.is_absolute() and logs.resolve() == logs and logs.parent.is_dir()
            and not any(logs.is_relative_to(p) for p in (base, out, src.ROOT)), "external comparison directory")
    require(action in ("run", "check"), "unknown action")
    observed = reader.report(base, out)
    common = observed["records"]["meter"]["ModuleCost"]["env"].copy()
    del common["LEAN_PATH"]
    checks = logs / "comparisons"
    records, result, elapsed, overhead = [], {}, {}, {}

    def invoke(directory, tag, cwd, args, path=None):
        extra = {"LEAN_PATH": path} if path is not None else {}
        if action == "run":
            w.trial.job(directory, tag, cwd, args, **extra)
        stamp = read(directory / (tag + ".status"))
        records.append(stamp)
        cmd, status = jobcost.successful(read(directory / (tag + ".cmd")), stamp, measured=True)
        same(cmd, dict(cwd=str(cwd), args=list(map(str, args)), timeout=jobcost.LIMIT, env=common | extra),
             "comparator arguments")
        raw = text(directory / (tag + ".stdout"))
        same(text(directory / (tag + ".stderr")), "", "comparator diagnostics")
        same(status, dict(cmd, code=0, elapsedNs=stamp["elapsedNs"], stdout=sha256(raw.encode()).hexdigest(),
                          stderr=sha256(b"").hexdigest()), "comparator receipt")
        return raw, stamp["elapsedNs"]

    if action == "run":
        logs.mkdir()
    for arm, folder in CONTROLS.items():
        target, control = logs / folder, logs / (folder + "-logs")
        if action == "run":
            for case in CASES:
                w.trial.write(target / ("Measured" + case.name + ".lean"), control_source(case, arm))
        overhead[arm] = {}
        for tag, args, path, case in direct_jobs(base, target):
            raw, overhead[arm][tag] = invoke(control, tag, target, args, path)
            direct_output(case, raw, stock=arm == "stock")
        inventory(target, [m + ext for m in src.NAMES for ext in (".lean", ".olean")])
        inventory(control, [tag + "." + leaf for tag in overhead[arm]
                            for leaf in ("cmd", "stdout", "stderr", "status")])
    pins = stamps(base, out, logs)
    if action == "run":
        w.trial.write(logs / "inputs.json", w.trial.encode(pins))
    same(read(logs / "inputs.json"), pins, "retained inputs")
    for tag, case, before, after in pairs(base, out, logs):
        args = ["lean", "-j1", "--run", CHECKER, before, after, case.name]
        if tag == "stock" + case.name:
            args.append("--stock")
        raw, elapsed[tag] = invoke(checks, tag, src.ROOT, args)
        summary = parse(raw)
        validate(case, tag, summary)
        result[tag] = summary
    jobcost.serial(records)
    inventory(checks, [tag + "." + leaf for tag in result for leaf in ("cmd", "stdout", "stderr", "status")])
    same(sorted(p.name for p in logs.iterdir()),
         ["comparisons", "inputs.json", "plain", "plain-logs", "stock", "stock-logs"], "comparison inventory")
    check_inputs(pins, base, out, logs)
    same(reader.support(base), observed["support"], "comparison support")
    return dict(schema="theseus.edited-body-comparison/2", inputs=pins, results=result, elapsedNs=elapsed,
                directControlNs=overhead, acceptance=False)


def validate(case, tag, summary):
    parent, getter = case.roots()
    site = "Observers.site" + case.side
    helpers = int(case.side == "B") if tag == "subproof" + case.name else case.helpers
    names = [parent, getter, site, site + "._proof_1", site + "._proof_2",
             *(f"{parent}._proof_{i + 1}" for i in range(helpers))]
    imports = ["Init", "Init", "EditInputs", "GetterData", "ReceiptProfiles", "Rank" + case.name, "Observers"]
    require(isinstance(summary["names"], list), "declaration inventory")
    expected = dict(case=case.name, module="Measured" + case.name, negative=True, imports=imports,
                    meter="ModuleCost", names=sorted(names))
    if tag == "stock" + case.name:
        changes = [parent + ":value"]
        if case.side == "A":
            changes.append(getter + ":value")
        else:
            changes.extend(f"{parent}._proof_{i}:{part}" for i in (1, 2, 3, 5) for part in ("type", "value"))
        expected["binderScopes"] = sorted(changes)
        require(isinstance(summary.get("binderScopes"), list), "stock scope inventory")
        summary = dict(summary, binderScopes=sorted(summary["binderScopes"]))
    same(dict(summary, names=sorted(summary["names"])), expected, "comparison controls or declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "check"))
    for name in ("ranked", "edited", "logs"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.action, args.ranked, args.edited, args.logs), sort_keys=True, indent=2))
