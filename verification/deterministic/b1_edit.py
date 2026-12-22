"""Reduce checked, distinct edited-module measurements. No launcher or acceptance verdict."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ARMS = {"edit": ("clean", "warm-lake", "warm-reuse"),
        "reuse": ("declaration-only", "subproof")}
MODE = {"clean": "direct", "warm-lake": "direct", "warm-reuse": "subproof",
        "declaration-only": "declaration", "subproof": "subproof"}
CASES = {"edit-a": "Count", "edit-b": "Reset"}
PASSES = ("fresh", "repeat")
COSTS = "raw setup dependency search validation replay checking elaboration".split()
TRIALS = range(1, 6)


def need(ok, why):
    if not ok:
        raise ValueError(why)


def key(x):
    return sha256(json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()


def roles(slots, routes):
    """Join the released obligations after b1_coverage.check. Never expand other rows."""
    selected = {k: s for k, s in slots.items() if s["row"] in ARMS}
    result, seen, cohorts = [], set(), {}
    for row, arms in ARMS.items():
        wave = 0
        for case in CASES:
            for trial in TRIALS:
                for n, arm in enumerate(arms if trial % 2 else reversed(arms)):
                    for output in PASSES:
                        identity = dict(row=row, case=case, edit=None, history=None, size=None,
                                        trial=trial, protocol="paired", arm=arm, order=n, output=output)
                        k = "slot/" + key(identity)
                        need(k in selected and k in routes, "missing edit slot")
                        s, r = selected[k], routes[k]
                        need(key({f: s[f] for f in identity}) == key(identity) and s["slot"] == k[5:]
                             and s["lane"] == "serial" and s["condition"] is None, "slot scope")
                        need(r["kind"] in ("driver", "additional") and type(r["ordinal"]) is int
                             and r["ordinal"] == 0 and type(r["wave"]) is int and r["wave"] > wave,
                             "nonserial route")
                        wave = r["wave"]
                        for f in ("command", "wave", "output"):
                            need((f, r[f]) not in seen, "aliased " + f)
                            seen.add((f, r[f]))
                        group = row, case, trial, output
                        baseline = cohorts.setdefault(group, k)
                        result.append(dict(key=k, row=row, case=case, trial=trial, arm=arm, output=output,
                                           module="Measured" + CASES[case], mode=MODE[arm], owner=baseline,
                                           ownerDirectory=routes[baseline]["output"],
                                           command=r["command"], directory=r["output"], wave=wave))
    need(len(result) == len(selected), "unexpected edit slot")
    return sorted(result, key=lambda a: a["wave"])


def approved(release, snapshot, plan, review, pin):
    """Read the independently reviewed roster, without proposing or launching any job."""
    prior = sys.path[:]
    try:
        sys.path.insert(0, str(HERE))
        import b1_coverage as c
        need(Path(c.__file__).resolve() == HERE / "b1_coverage.py", "coverage import")
    finally:
        sys.path[:] = prior
    routes = dict(c.check(release, snapshot, plan, review, pin)["final"])
    _, matrix, panel = c.policies()
    slots, _ = c.inventory(matrix, panel, c.read(review, pin)["decisions"])
    return [dict(role, review=pin) for role in roles(slots, routes)]


def costs(row):
    need(set(row) == set(COSTS) and all(type(v) is int and v >= 0 for v in row.values()),
         "counter inventory")
    need(row["raw"] > 0 and row["raw"] == row["checking"] + row["search"] + row["elaboration"],
         "heartbeat partition")
    return row


def module_costs(case, rows):
    """Subtotal the authenticated ModuleCost rows. Only unnamed commands are setup."""
    site = "Observers.site" + {"edit-a": "A", "edit-b": "B"}[case]
    setup_raw, last, checks = 0, 0, {}
    binding = None
    for row in rows:
        start, stop = row["start"], row["stop"]
        need(row["schema"] == "theseus.module-command/1" and last <= start < stop
             and row["raw"] == stop-start == row["checking"] + row["elaboration"], "command partition")
        last = stop
        if row["name"] is None:
            need(row["kind"] != "Lean.Parser.Command.declaration" and row["checking"] == 0
                 and row["intervals"] == row["kernelLabels"] == [], "unexpected setup check")
            setup_raw += row["raw"]
            continue
        need(row["name"] == site and binding is None and row["kind"] == "Lean.Parser.Command.declaration",
             "wrong or duplicate site")
        binding = {k: row[k] for k in ("raw", "checking", "elaboration")}
        names = [site + suffix for suffix in ("._proof_1", "._proof_2", "")]
        need(row["kernelLabels"] == [f"typechecking declarations [{n}]" for n in names], "site labels")
        cursor = start
        for label, event in zip(names, row["intervals"], strict=True):
            need(cursor <= event["start"] < event["stop"] <= stop, "site checking interval")
            checks[label] = event["stop"] - event["start"]
            cursor = event["stop"]
        need(sum(checks.values()) == binding["checking"], "site checks")
    need(binding is not None, "missing site")
    return dict(moduleSetup=dict(commands=len(rows)-1, raw=setup_raw),
                site=binding, siteChecks=checks, extra=rows)


def summarize(role, view, policy):
    """Consume warm.check_whole.measure output, never a two-command or supplied aggregate total."""
    mode = role["mode"]
    attempts, rest = view["attempts"], view["extra"]
    need(type(policy) is list and policy and all(type(n) is str and n for n in policy),
         "empty search policy")
    need(attempts == ([] if mode == "subproof" else policy), "attempt coverage")
    need(len(rest) == (14 if role["case"] == "edit-a" else 15), "command coverage")
    p, g, t = (costs(v) for v in (view["parent"]["costs"], view["getter"]["costs"], view["totals"]))
    need((p["search"] > 0) == bool(attempts) and not g["search"] and p["validation"] > 0,
         "parent search or validation")
    need((p["replay"] > 0) == (mode == "subproof")
         and (g["replay"] > 0) == (mode != "direct")
         and (not g["replay"] or g["validation"] > 0), "getter or node replay")
    for name in COSTS:
        need(t[name] == p[name] + g[name] + sum(c.get(name, 0) for c in rest), "whole module total")
    need(type(view["gaps"]) is int and view["gaps"] >= 0
         and view["span"] == t["raw"] + view["gaps"], "module gaps")
    detail = module_costs(role["case"], rest)
    # The warm reader's setup column only includes marks inside cost_theorem.
    # All unnamed cost_cmd heartbeats are already in raw and elaboration.
    setup = detail["moduleSetup"]["raw"]
    need(t["raw"] == p["raw"] + g["raw"] + setup + detail["site"]["raw"], "module decomposition")
    totals = dict(t, setup=t["setup"] + setup)
    return dict(steps=len(attempts), attempts=attempts, totals=totals, parent=p, getter=g, **detail,
                parentIntervals=view["parent"]["intervals"], getterIntervals=view["getter"]["intervals"],
                gaps=view["gaps"], span=view["span"])


def delta(a, b):
    """Difference of observations at the same repetition, before any aggregation."""
    out = {"steps": a["steps"] - b["steps"], "gaps": a["gaps"] - b["gaps"]}
    for scope in ("totals", "parent", "getter"):
        for metric in COSTS:
            out[scope + "." + metric] = a[scope][metric] - b[scope][metric]
    out["moduleSetup.raw"] = a["moduleSetup"]["raw"] - b["moduleSetup"]["raw"]
    for scope in ("site", "siteChecks"):
        need(a[scope].keys() == b[scope].keys(), "crossed sites")
        for metric in a[scope]:
            out[scope + "." + metric] = a[scope][metric] - b[scope][metric]
    return out


def reduce_series(ordered, observations):
    """Use only in-memory outputs of a trusted record reader. Never read submitted result JSON here."""
    need(len(ordered) == 100 and len(observations) == len(ordered), "incomplete edit series")
    seen, table, end = set(), {}, 0
    policies, profiles, environments, starts = {}, {}, set(), {}
    for role, obs in zip(ordered, observations, strict=True):
        need(obs["role"] == key(role), "wrong slot or crossed arms")
        need(obs["status"] not in seen, "duplicate process receipt")
        seen.add(obs["status"])
        usage = obs["usage"]
        lo, hi = usage["startNs"], usage["endNs"]
        need(type(lo) is type(hi) is int and end <= lo < hi and 0 < lo
             and usage["outcome"] == "passed" and hi-lo <= 240 * 10**9, "failure or overlap")
        end = hi
        name = role["case"]
        need(obs["policy"] == policies.setdefault(name, obs["policy"]), "policy drift")
        need(obs["source"] == profiles.setdefault((name, role["mode"]), obs["source"]), "source mismatch")
        environments.add(obs["environment"])
        if role["arm"] != "clean":
            need(starts.setdefault(role["owner"], obs["before"]) == obs["before"],
                 "different warm starting inventories")
        view = summarize(role, obs["view"], obs["policy"])
        identity = tuple(role[f] for f in ("row", "case", "output", "arm", "trial"))
        need(identity not in table, "duplicate arm")
        table[identity] = dict(**view, role=role, status=obs["status"], usage=usage,
                               source=obs["source"], environment=obs["environment"],
                               before=obs["before"], after=obs["after"])
    need(len(environments) == 1, "environment drift")
    comparisons = []
    for row, arms in ARMS.items():
        for case in CASES:
            for output in PASSES:
                for control in arms[:-1]:
                    pairs = []
                    for trial in TRIALS:
                        a, b = (table[row, case, output, arm, trial] for arm in (control, arms[-1]))
                        pairs.append(dict(trial=trial, control=a["role"]["key"], target=b["role"]["key"],
                                          difference=delta(a, b)))
                    med = {k: sorted(t["difference"][k] for t in pairs)[2]
                           for k in pairs[0]["difference"]}
                    group = dict(row=row, case=case, output=output, control=control, target=arms[-1],
                                 pairs=pairs, median=med)
                    if row == "edit":
                        group["strictlyPositive"] = med["steps"] > 0 and med["totals.elaboration"] > 0
                    else:
                        group["omittedFromParentTrace"] = policies[case]
                    comparisons.append(group)
    return dict(schema="theseus.b1-edit-counters/2", scope="edited-module-commands",
                observations=list(table.values()), comparisons=comparisons,
                editMediansPositive=all(g["strictlyPositive"] for g in comparisons if g["row"] == "edit"),
                acceptance=False, outcome3=None, unverified=[
                    "in-trial baseline and equivalent isolated copies", "clean reconstruction and actual support",
                    "sidecar provenance and no shared answers", "unsuccessful attempts and retries outside the module",
                    "kernel replay, audits, negative controls, judgment equality and no duplicate search in validation",
                    "outer costs, serial isolation and separate live editor observations"])
