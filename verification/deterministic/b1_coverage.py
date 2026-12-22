"""Reconcile approved plans with the launch policy. No execution or acceptance credit."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_order as order
from b1_order import need


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def key(obj):
    return digest(encode(obj))


def fields(obj, names):
    need(isinstance(obj, dict) and set(obj) == set(names.split()), "wrong schema fields")


def label(s):
    return isinstance(s, str) and re.fullmatch(r"[A-Za-z0-9][-A-Za-z0-9_.]*", s) is not None


def read(path, pin):
    def unique(pairs):
        result = dict(pairs)
        need(len(result) == len(pairs), "duplicate JSON key")
        return result
    need(path.absolute() == path.resolve() and path.is_file(), "indirect or missing input")
    raw = path.read_bytes()
    need(digest(raw) == pin, "changed " + path.name)
    obj = json.loads(raw.decode("utf8"), object_pairs_hook=unique)
    encode(obj)
    return obj


BASE = "verification/deterministic/"
MATRIX = "matrix/plan.json"
PANEL = "panel/direct-v1.json"
LAUNCH = "26b7344866674b333306243947ef40151bfea25913e3343fb2d60df919089b92"


def policies():
    launch = read(HERE / "baseline-policy.json", LAUNCH)
    policy = launch["preservation"]
    matrix, panel = (read(HERE / f, policy[f]) for f in (MATRIX, PANEL))
    need(all(type(n) is int and n == 1 for n in
             (launch["version"], matrix["version"], panel["schema"])), "policy versions")
    need(launch["launch"] == panel["revision"] == matrix["launch"]
         and launch["tree"] == panel["tree"], "launch binding")
    return launch, matrix, panel


def inputs(launch, release, snapshot, review):
    old = read(release, launch["plan_sha256"])
    stages = old["stages"]
    need(old["pending"] == [] and isinstance(stages, list) and len(stages) == 66
         and all(map(label, stages)) and len(set(stages)) == len(stages), "incomplete release")
    roster = read(snapshot, review["snapshot"])
    fields(roster, "schema kind source count checks sourceSha256")
    src = roster["source"]
    fields(src, "commit tree files")
    need(roster["schema"] == "theseus.b1-source/1" and roster["kind"] == "git-objects"
         and type(roster["count"]) is int and roster["count"] == len(src["files"])
         and digest(encode(src) + b"\n") == roster["sourceSha256"]
         and re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", src["commit"])
         and src["commit"] != launch["launch"] and len(src["commit"]) == len(src["tree"])
         and re.fullmatch("[0-9a-f]+", src["tree"]), "source binding")
    for f, pin in (("baseline-policy.json", LAUNCH), (MATRIX, launch["preservation"][MATRIX]),
                   (PANEL, launch["preservation"][PANEL])):
        need(src["files"][BASE + f]["sha256"] == pin, "policy differs in B1")
    for name in ("b1_coverage.py", "b1_order.py"):
        need(src["files"][BASE + name]["sha256"] == digest((HERE / name).read_bytes()),
             "unmatched local reader")
    return stages, src


def slots(matrix, decisions):
    """Derive matrix/check.py v1 identities without importing a submitted plan expander."""
    rows = matrix["rows"]
    need(isinstance(decisions, list) and decisions == sorted(set(decisions))
         and set(decisions) <= {r["id"] for r in rows if r["protocol"] == "compare"},
         "invalid decision list")
    for row in rows:
        name = row["id"]
        for profile in [row["protocol"]] + (["paired"] if name in decisions else []):
            protocol = matrix["protocols"][profile]
            for case in row["applications"]:
                controls = [c.partition("@")[0] for c in row["controls"]
                            if "@" not in c or c.endswith("@" + case)]
                need(controls and row["replay"], "uncovered controls or replay")
                for history in row.get("histories", [None]):
                    for edit in row.get("edits", {}).get(case, [None]):
                        for size in row.get("sizes", [None]):
                            for trial in range(1, protocol["repeats"] + 1):
                                arms = row["arms"]
                                if protocol["order"] == "alternating" and trial % 2 == 0:
                                    arms = arms[::-1]
                                for order, arm in enumerate(arms):
                                    for output in row.get("passes", protocol.get("passes", ["first"])):
                                        identity = dict(row=name, case=case, edit=edit, history=history,
                                                        size=size, trial=trial, protocol=profile,
                                                        arm=arm, order=order, output=output)
                                        yield dict(**identity, slot=key(identity), controls=controls,
                                                   replay=row["replay"], lane=protocol["lane"],
                                                   policy=key(row), cohort=matrix["cases"][case]["cohort"],
                                                   condition=row.get("condition", {}).get(case),
                                                   input=row.get("inputs", {}).get(case, row["input"]))


def inventory(matrix, panel, decisions):
    expanded = list(slots(matrix, decisions))
    all_slots = {"slot/" + s["slot"]: s for s in expanded}
    need(len(all_slots) == len(expanded), "duplicate slot")
    groups = order.groups(all_slots)
    schedule = [(f"{s['row']}-{s['trial']}", s["arm"], s["output"]) for s in expanded
                if s["row"] in ("noise", "impact")]
    need(schedule == [(r["id"], arm, output) for r in panel["schedule"]
                      for arm in r["order"] for output in panel["passes"]], "panel crossover")
    return all_slots, groups


def obligations(launch, matrix, panel, stages, src, decisions, gates):
    """Rebuild identities before decoding any submitted commands."""
    need(not {"unrestricted-check", "preserve"}.intersection(stages), "release naming collision")
    old = [*stages, "unrestricted-check"]
    b0 = {s: "scripts/framework_accept.py" for s in stages}
    b0["unrestricted-check"] = "baseline.py check"
    for gate in launch["preservation"]["supplement"]:
        name = gate["stage"]
        need(name not in old and set(gate["requires"]) <= set(old)
             and gate["resource"] == "serial", "supplement dependency")
        old.append(name)
        b0[name] = {"stage": "reverse/gates.py check", "policy": gate}
    all_slots, groups = inventory(matrix, panel, decisions)
    expected, sequences = {}, {}

    def add(k, series, spec, lane="serial", revision=None):
        need(k not in expected, "duplicate obligation")
        expected[k] = dict(policy=key(spec), lane=lane, revision=revision or src["commit"])
        if series:
            sequences.setdefault(series, []).append(k)

    add("driver-tests", None, src["commit"])
    for part in order.CONTROL:
        add(part, None, [part, key(matrix), src["commit"]])
    for s in stages:
        add("legacy/" + s, "legacy", [launch["plan_sha256"], s])
    for k, slot in all_slots.items():
        row = slot["row"]
        if row == "preserve":
            need(slot["arm"] == "B0" and "preserve" not in b0, "preservation binding")
            b0["preserve"] = dict(slot=k, requires=old, policy=key(slot))
            continue
        spec = slot
        if row in ("noise", "impact"):
            spec = dict(slot, panel=launch["preservation"][PANEL])
        revision = launch["launch"] if slot["arm"] in ("B0", "B0a", "B0b") else src["commit"]
        add(k, row, spec, slot["lane"], revision)
    need("preserve" in b0, "lost preservation reference")
    for row in order.CONFIRM:
        for k in sequences[row]:
            add("confirm/" + k, "confirm", ["reproduction", expected[k]])
    for mode, kind in matrix["modes"].items():
        for part in order.PARTS:
            add(f"mode/{mode}/{part}", "mode/" + mode,
                [mode, kind, part, matrix["schedule"]["campaignCounts"]])
    need(isinstance(gates, list), "gate review")
    for gate in gates:
        fields(gate, "id policy")
        need(label(gate["id"]) and re.fullmatch("[0-9a-f]{64}", gate["policy"]), "gate policy")
        add("new/" + gate["id"], "review", gate)
    return b0, all_slots, groups, expected, sequences


def command_arg(a):
    if not (isinstance(a, str) and a and "\0" not in a):
        return False
    flag = a.partition("=")[0]
    return not (flag.startswith("--t") and "--through".startswith(flag))


def reconcile(matrix, plan, lock, src, all_slots, groups, expected, sequences):
    fields(plan, "schema commit tree driver pending stages")
    need(plan["schema"] == "theseus.b1-plan/1" and plan["commit"] == src["commit"]
         and plan["tree"] == src["tree"] and plan["driver"] in src["files"]
         and plan["driver"].endswith(".py") and plan["driver"] != "scripts/framework_accept.py"
         and plan["pending"] == [], "wrong or incomplete B1 plan")
    approved = lock["eligible"]
    need(isinstance(approved, list) and approved == sorted(set(approved)) and
         all(k in expected and expected[k]["lane"] == "independent" for k in approved),
         "unapproved leaf")
    ceiling = lock["ceiling"]
    need(type(ceiling) is int and ceiling in (1, 2, 4, 6), "worker ceiling")
    need(isinstance(lock["additional"], list) and isinstance(lock["requires"], list)
         and isinstance(plan["stages"], list) and plan["stages"], "empty or malformed plan")
    extra = {}
    for row in lock["additional"]:
        fields(row, "after job")
        extra.setdefault(row["after"], []).append(row["job"])
    names, outputs, commands = set(), set(), set()
    routes, positions, parallel = {}, {}, []
    wave = 0
    for stage in plan["stages"]:
        fields(stage, "name jobs")
        name, jobs = stage["name"], stage["jobs"]
        need(label(name) and name not in names and isinstance(jobs, list) and jobs,
             "empty or duplicate driver stage")
        need(len(jobs) <= ceiling, "excess workers")
        names.add(name)
        # Each additional command gets its own completion barrier after this stage.
        batches = [("driver", jobs)] + [("additional", [j]) for j in extra.pop(name, [])]
        for kind, batch in batches:
            wave += 1
            for j in batch:
                fields(j, "keys revision policy lane condition argv env output")
                keys, argv, env, out = (j[f] for f in ("keys", "argv", "env", "output"))
                need(isinstance(keys, list) and keys and all(isinstance(k, str) and k in expected
                     and k not in routes for k in keys), "unknown or duplicate obligation")
                first = keys[0]
                need(keys == groups.get(first, [first]), "split or reordered job")
                need(j["policy"] == key([expected[k] for k in keys]) and
                     all(j["revision"] == expected[k]["revision"] and j["lane"] == expected[k]["lane"]
                         for k in keys), "stale trial binding " + first)
                need(j["condition"] == all_slots.get(first, {}).get("condition"), "condition")
                if kind == "additional":
                    need(first in all_slots and first not in groups and
                         first not in sequences["acceptance"] and j["lane"] != "sealed",
                         "required driver gate delegated")
                if len(batch) > 1:
                    need(first in approved, "unapproved parallel work")
                    parallel.append(first)
                need(isinstance(argv, list) and argv and all(command_arg(a) for a in argv)
                     and isinstance(env, dict) and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", f)
                     and isinstance(v, str) and "\0" not in v for f, v in env.items()),
                     "partial or malformed command")
                signature = key([j["revision"], argv, env])
                need(label(out) and out not in outputs and signature not in commands,
                     "aliased output or command")
                outputs.add(out)
                commands.add(signature)
                for i, k in enumerate(keys):
                    routes[k] = dict(kind=kind, stage=name, wave=wave, output=out,
                                     ordinal=i, command=key(j))
                    positions[k] = wave
    need(not extra and routes.keys() == expected.keys(), "missing obligations or unknown anchor")
    indices = {k: i for i, k in enumerate(routes)}
    for family, group in sequences.items():
        order_seen = [indices[k] for k in group]
        need(order_seen == sorted(order_seen), "wrong merge order " + family)
    order.validate(matrix, sequences, positions, parallel, lock["requires"])
    return routes


def reservations(release, snapshot, scope, pin):
    """Expose the required job fields before a driver supplies its command lines."""
    lock = read(scope, pin)
    fields(lock, "schema launch snapshot decisions gates")
    need(lock["schema"] == "theseus.b1-scope/1" and lock["launch"] == LAUNCH, "scope binding")
    launch, matrix, panel = policies()
    stages, src = inputs(launch, release, snapshot, lock)
    historical, all_slots, groups, expected, series = obligations(
        launch, matrix, panel, stages, src, lock["decisions"], lock["gates"])
    jobs = []
    for k, attrs in expected.items():
        keys = groups.get(k, [k])
        if keys[0] == k:
            jobs.append(dict(keys=keys, revision=attrs["revision"], lane=attrs["lane"],
                             policy=key([expected[t] for t in keys]),
                             condition=all_slots.get(k, {}).get("condition")))
    return dict(schema="theseus.b1-reservations/1", status="planning-only", scope=pin,
                historical=historical, jobs=jobs, series=series, commit=src["commit"], tree=src["tree"])


def check(release, snapshot, plan, review, pin):
    lock = read(review, pin)
    fields(lock, "schema launch snapshot plan decisions gates additional ceiling eligible requires")
    need(lock["schema"] == "theseus.coverage-review/1" and lock["launch"] == LAUNCH,
         "review binding")
    launch, matrix, panel = policies()
    stages, src = inputs(launch, release, snapshot, lock)
    historical, *args = obligations(launch, matrix, panel, stages, src, lock["decisions"], lock["gates"])
    routes = reconcile(matrix, read(plan, lock["plan"]), lock, src, *args)
    return dict(schema="theseus.static-coverage/1", review=pin, historical=historical,
                final=list(routes.items()), status="planning-only")


def public(decisions):
    _, matrix, panel = policies()
    records, bundles = inventory(matrix, panel, decisions)
    return dict(schema="theseus.reservations/1", launch=LAUNCH, slots=list(records.values()),
                decisions=decisions, controllers=[v for k, v in bundles.items() if k == v[0]],
                modes=matrix["modes"], parts=order.PARTS, status="planning-only")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="action", required=True)
    view = commands.add_parser("inventory", allow_abbrev=False)
    view.add_argument("--decision", action="append", default=[])
    prepare = commands.add_parser("reservations", allow_abbrev=False)
    for arg in ("release", "snapshot", "scope"):
        prepare.add_argument(arg, type=Path)
    prepare.add_argument("--pin", required=True)
    verify = commands.add_parser("check", allow_abbrev=False)
    for arg in ("release", "snapshot", "plan", "review"):
        verify.add_argument(arg, type=Path)
    verify.add_argument("--pin", required=True)
    opts = vars(parser.parse_args())
    action = opts.pop("action")
    if action == "inventory":
        result = public(sorted(opts["decision"]))
    elif action == "reservations":
        result = reservations(**opts)
    else:
        result = check(**opts)
    sys.stdout.buffer.write(encode(result) + b"\n")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError, RecursionError) as exc:
        sys.exit(f"coverage rejected: {exc}")
