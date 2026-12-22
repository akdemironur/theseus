"""Rebuild the edit subledger from independently reviewed routes and authenticated outer events."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
prior_path = sys.path[:]
try:
    sys.path.insert(0, str(HERE))
    import b1_coverage as coverage
    import b1_edit as edit
    import b1_edit_join as join
    from b1_edit_join import ROOT, base, need, key, same, digest
finally:
    sys.path[:] = prior_path

SELF = "verification/deterministic/b1_edit_review.py"


def sha(value):
    need(type(value) is str and re.fullmatch("[0-9a-f]{64}", value), "expected SHA-256")
    return value


def comparisons(run, joins, src, roles, *, review, options, snapshot, checkpoint):
    """The authorization is provisioned after scope and plan review, before measurements."""
    need(run.parent == joins.parent and run != joins, "separate sibling roots required")
    need(len(roles) == 100 and all(r["review"] == review for r in roles), "role review")
    waves = [r["wave"] for r in roles]
    need(waves == sorted(set(waves)) and waves[-1] < checkpoint, "join window")
    batches = []
    for i, (rs, _) in enumerate(join.groups(roles, [None] * len(roles))):
        spec = join.bind(run, joins, src, rs)
        same(spec["roles"], [key(r) for r in rs], "role pins")
        same(spec["folder"], str(joins / ("join-" + key(spec["group"]))), "join directory")
        batches.append(dict(index=i, group=spec["group"], keys=[r["key"] for r in rs],
                            folder=spec["folder"], policy=key(spec)))
    need(len({g["folder"] for g in batches}) == len(batches) == 20, "semantic coverage")
    return dict(schema="theseus.b1-edit-authorization/1", review=sha(review), options=sha(options),
                snapshot=sha(snapshot), run=str(run), joins=str(joins), afterWave=waves[-1],
                beforeWave=waves[-1]+1, checkpoint11=checkpoint, groups=batches)


def prepare(release, snapshot, plan, review, pin, run, joins, options):
    """Bind every command, even when the review pins an otherwise legal replacement."""
    lock = coverage.read(review, pin)
    routes = dict(coverage.check(release, snapshot, plan, review, pin)["final"])
    src = coverage.read(snapshot, lock["snapshot"])["source"]
    same(digest(ROOT / SELF), src["files"][SELF]["sha256"], "review reader")
    _, matrix, panel = coverage.policies()
    slots, _ = coverage.inventory(matrix, panel, lock["decisions"])
    roles = [dict(r, review=pin) for r in edit.roles(slots, routes)]
    for r in roles:
        expected = base.bind(run, src, slots[r["key"]])
        same(key(expected), r["command"], "reviewed slot command")
        same(r["directory"], expected["output"], "slot directory")
    policy = comparisons(run, joins, src, roles, review=pin, options=options,
                         snapshot=lock["snapshot"], checkpoint=routes["checkpoint-11"]["wave"])
    return src, slots, roles, policy


def event(record, name, command, after, seen):
    coverage.fields(record, "name command startNs endNs receipt")
    same([record["name"], record["command"]], [name, command], "outer route")
    lo, hi = record["startNs"], record["endNs"]
    need(type(lo) is type(hi) is int and after <= lo < hi, "outer overlap")
    receipt = sha(record["receipt"])
    need(receipt not in seen, "duplicate outer receipt")
    seen.add(receipt)
    return lo, hi, receipt


def inside(lo, hi, clock):
    need(lo <= clock["startNs"] < clock["endNs"] <= hi, "escaped outer interval")


def check(release, snapshot, plan, review, pin, run, joins, options, authorization, events, event_pin):
    """Read-only. Supervisor supplies both independent pins and owns the next wave's clock."""
    src, slots, roles, policy = prepare(release, snapshot, plan, review, pin, run, joins, options)
    same(key(policy), sha(authorization), "comparison policy")
    ledger = coverage.read(events, event_pin)
    coverage.fields(ledger, "schema authorization measured joins nextWave")
    same([ledger["schema"], ledger["authorization"]], ["theseus.b1-edit-events/1", authorization],
         "event binding")
    need(all(type(ledger[f]) is list and len(ledger[f]) == n for f, n in [("measured", 100), ("joins", 20)]),
         "outer coverage")
    owners, seen, observations, end = {}, set(), [], 1
    for r, outer in zip(roles, ledger["measured"], strict=True):
        lo, end, stdout = event(outer, r["key"], r["command"], end, seen)
        owner = r["owner"]
        first = owner == r["key"]
        need(first == (owner not in owners), "baseline order")
        obs = base.checked_observation(run, src, slots[r["key"]], r, stdout, owners.get(owner))
        same(obs["supervisor"], stdout, "slot receipt")
        same(owners.setdefault(owner, obs["baseline"]), obs["baseline"], "crossed baselines")
        for prep in obs["preparation"]:
            inside(lo, end, prep["clock"])
        inside(lo, end, obs["clock"])
        observations.append(obs)
    # Validate the full series before consuming a single comparison.
    base.reduce_series(roles, observations)
    need(len(owners) == 40, "baseline count")
    reports = []
    for (rs, os), spec, outer in zip(join.groups(roles, observations), policy["groups"], ledger["joins"], strict=True):
        lo, end, report_pin = event(outer, Path(spec["folder"]).name, spec["policy"], end, seen)
        report = join.verify(run, joins, src, rs, os, spec["policy"], report_pin)
        inside(lo, end, report["clock"])
        reports.append(report)
    barrier = ledger["nextWave"]
    coverage.fields(barrier, "wave startNs")
    same(barrier["wave"], policy["beforeWave"], "wrong barrier")
    need(type(barrier["startNs"]) is int and end <= barrier["startNs"], "delayed comparisons")
    result = join.account(roles, observations, reports)
    return dict(schema="theseus.b1-edit-review/1", review=pin, authorization=authorization, events=event_pin,
                nextWave=barrier, **result)
