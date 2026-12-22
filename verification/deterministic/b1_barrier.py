"""Authenticated outer wave and cost accounting. No execution or proof credit.

The caller supplies a live b1_coverage.check result, independently pinned
selection and telemetry, and optional checked pilot and edit bindings.
"""
from collections import Counter, defaultdict
from pathlib import Path
from itertools import groupby
import json
import os
import re
import stat
import sys

saved_path = sys.path[:]
try:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import b1_coverage as c
    from b1_coverage import key, need, fields
    import b1_edit as edit
finally:
    sys.path[:] = saved_path

POLICY = "theseus.b1-barrier-policy/1"
EVENTS = "theseus.b1-barrier-events/1"
RECOVERY_POLICY = "theseus.b1-barrier-policy/2"
RECOVERY_EVENTS = "theseus.b1-barrier-events/2"
LIMIT = 128 << 20


def same(actual, wanted, field):
    need(c.encode(actual) == c.encode(wanted), "wrong " + field)


def sha(pin):
    need(type(pin) is str and re.fullmatch("[a-f0-9]{64}", pin), "invalid SHA-256")
    return pin


def integer(n, minimum=0):
    need(type(n) is int and minimum <= n < 2**63, "invalid count or clock")
    return n


def capture(path, pin):
    """Read one regular inode through a chain of pinned parent descriptors.

    No exists/resolve, no separate hash pass, no retry, no reopening supplied
    paths. A rename after capture cannot change the bytes returned to JSON.
    """
    sha(pin)
    need(isinstance(path, Path) and path.anchor == "/" and len(path.parts) >= 2
         and ".." not in path.parts, "absolute direct POSIX path required")
    flags = os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open("/", flags | os.O_DIRECTORY)
    try:
        for i, part in enumerate(path.parts[1:], 1):
            directory = os.O_DIRECTORY if i + 1 < len(path.parts) else 0
            child = os.open(part, flags | directory, dir_fd=fd)
            os.close(fd)
            fd = child
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and 0 < before.st_size <= LIMIT,
             "special, aliased or oversized input")
        raw = bytearray()
        while len(raw) < before.st_size:
            block = os.read(fd, min(1 << 20, before.st_size - len(raw)))
            need(block, "short read")
            raw.extend(block)
        need(not os.read(fd, 1), "growing input")
        after = os.fstat(fd)
        for name in ("st_dev", "st_ino", "st_size", "st_mode", "st_nlink", "st_ctime_ns", "st_mtime_ns"):
            need(getattr(before, name) == getattr(after, name), "unstable input")
    finally:
        os.close(fd)
    need(c.digest(raw) == pin, "untrusted bytes")
    def distinct(items):
        result = dict(items)
        need(len(result) == len(items), "duplicate field")
        return result
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=distinct)
    c.encode(data)
    return data


def profile(job, slots, revision, launch):
    """Domain separation, including a newly measured launch-revision comparator."""
    first = job["keys"][0]
    if first.startswith("legacy/"):
        scope = "legacy-current"
    elif first.startswith("confirm/"):
        scope = "reproduction"
    elif first.startswith("mode/"):
        scope = "campaign"
    elif first.startswith("new/"):
        scope = "review-gate"
    elif first in slots:
        slot = slots[first]
        scope = "matrix/" + slot["row"]
        if slot["arm"] in ("B0", "B0a", "B0b"):
            scope = "launch-comparison/" + slot["row"]
            revision = launch
        need(slot["row"] != "preserve", "historical-only key")
    else:
        scope = "controller"
    same(job["revision"], revision, "profile revision")
    return scope


def schedule(approved, lock, plan, slots, launch):
    """Independently rejoin every ordinal, including the extra serial jobs.

    'approved' must come from coverage.check in memory. This does not
    replace coverage.reconcile or grant authority to submitted commands.
    """
    same([approved["schema"], approved["status"]], ["theseus.static-coverage/1", "planning-only"], "coverage")
    same([lock["schema"], lock["launch"], plan["schema"], plan["pending"]],
         ["theseus.coverage-review/1", c.LAUNCH, "theseus.b1-plan/1", []], "review")
    expected, jobs, seen, extra = [], [], set(), defaultdict(list)
    for entry in lock["additional"]:
        extra[entry["after"]].append(entry["job"])
    wave = 0
    for stage in plan["stages"]:
        label = stage["name"]
        batches = [("driver", stage["jobs"])] + [("additional", [j]) for j in extra.pop(label, [])]
        for kind, batch in batches:
            wave += 1
            need(0 < len(batch) <= lock["ceiling"], "wave ceiling")
            for j in batch:
                keys = j["keys"]
                cmd = key(j)
                if len(batch) > 1:
                    need(len(keys) == 1 and keys[0] in lock["eligible"] and j["lane"] == "independent",
                         "unapproved parallel member")
                for i, k in enumerate(keys):
                    need(k not in seen, "duplicate reservation")
                    seen.add(k)
                    expected.append([k, dict(kind=kind, stage=label, wave=wave, output=j["output"],
                                             ordinal=i, command=cmd)])
                jobs.append(dict(name=keys[0], keys=keys, command=cmd, output=j["output"], wave=wave,
                                 lane=j["lane"], revision=j["revision"], scope=profile(j, slots, plan["commit"], launch)))
    need(not extra and jobs, "unconsumed additional job")
    same(approved["final"], expected, "reviewed routes")
    for field in ("name", "output", "command"):
        need(len({j[field] for j in jobs}) == len(jobs), "aliased " + field)
    return jobs


def inserts(approved, lock, plan, slots, auth, pin):
    """Authenticate a live b1_edit_review.comparisons policy. No plan self-hash."""
    same(key(auth), sha(pin), "join authority")
    routes = dict(approved["final"])
    roles = edit.roles(slots, routes)
    wave = roles[-1]["wave"]
    checkpoint = routes["checkpoint-11"]["wave"]
    same([auth["schema"], auth["review"], auth["snapshot"], auth["afterWave"], auth["beforeWave"],
          auth["checkpoint11"]], ["theseus.b1-edit-authorization/1", approved["review"], lock["snapshot"],
                                  wave, wave+1, checkpoint], "comparison boundary")
    need(wave < checkpoint and len(roles) == 100 and len(auth["groups"]) == 20, "comparison scope")
    groups = {}
    for r in roles:
        groups.setdefault((r["row"], r["trial"], r["output"]), []).append(r["key"])
    result = []
    for i, ((row, trial, output), keys) in enumerate(groups.items()):
        spec = auth["groups"][i]
        shape = dict(row=row, trial=trial, output=output)
        name = "join-" + key(shape)
        same([spec["index"], spec["group"], spec["keys"], spec["folder"]],
             [i, shape, keys, str(Path(auth["joins"]) / name)], "comparison role order")
        result.append(dict(name=name, keys=[], command=sha(spec["policy"]), output=name,
                           wave=wave, lane="serial", revision=plan["commit"], scope="edit-join", inputs=keys))
    need(len(result) == len({e["command"] for e in result}) == 20, "aliased joins")
    return roles, result


def shape(job):
    """The expected process identity. Join rows are audits, not additional slots."""
    return {k: job[k] for k in ("name", "command", "keys", "output", "wave", "scope", "revision", "lane")}


def selected(jobs, policy, joins):
    """Selection is itself authenticated. A multi-key command is never split."""
    roster = policy["owners"]
    need(type(roster) is list and roster, "empty owner projection")
    names = [p["name"] for p in roster]
    requested = set(names)
    need(len(requested) == len(names), "duplicate selected owner")
    by_wave = defaultdict(list)
    for job in jobs:
        by_wave[job["wave"]].append(job)
    ordered = []
    for wave, batch in by_wave.items():
        ordered.extend(j for j in batch if j["name"] in requested)
        if joins and wave == joins[0]["wave"]:
            ordered.extend(joins)
    same([j["name"] for j in ordered], names, "selection or join placement")
    need(len({j["command"] for j in ordered}) == len(names), "repeated outer identity")
    if joins:
        keys = {k for j in joins for k in j["inputs"]}
        following = by_wave[joins[0]["wave"]+1]
        need(keys <= requested and following and all(j["name"] in requested for j in following),
             "edit series and actual next wave required")
    missing = [k for j in jobs if j["name"] not in requested for k in j["keys"]]
    if policy["mode"] == "full":
        need(not missing and joins, "incomplete full schedule")
    else:
        need(policy["mode"] == "projection", "unknown coverage mode")
    previously = {}
    for j, spec in zip(ordered, roster, strict=True):
        fields(spec, "name profile visibility reads maxWallNs maxPeakKiB")
        sha(spec["profile"])
        sha(spec["visibility"])
        for f in ("maxWallNs", "maxPeakKiB"):
            if spec[f] is not None:
                integer(spec[f], 1)
        read = spec["reads"]
        need(type(read) is list and len(read) == len(set(read)), "bad input list")
        if j["scope"] == "edit-join":
            same(read, j["inputs"], "comparison visibility")
        for parent in read:
            need(parent in previously and (previously[parent] < j["wave"] or j["scope"] == "edit-join"),
                 "future, missing or same-wave input " + parent)
        previously[j["name"]] = j["wave"]
    return ordered, missing


def cost(record, job, policy, prior, receipts, attempt=1, stop=None):
    fields(record, "owner profile visibility reads receipt startNs endNs elapsedNs exit attempt "
                   "processes userUs systemUs peakKiB stdout stderr interval")
    same(record["owner"], shape(job), "process owner or profile")
    same([record["profile"], record["visibility"]], [policy["profile"], policy["visibility"]],
         "observed limits or visibility")
    same(record["reads"], [[n, prior[n]["receipt"]] for n in policy["reads"]], "visible inputs")
    same(record["attempt"], attempt, "attempt order")
    if stop is None:
        same(record["exit"], 0, "failed terminal event")
    else:
        need(type(record["exit"]) is int and record["exit"] != 0, "missing stop status")
    receipt = sha(record["receipt"])
    need(receipt not in receipts, "aliased outer receipt")
    receipts.add(receipt)
    sha(record["stdout"])
    sha(record["stderr"])
    lo, hi = integer(record["startNs"], 1), integer(record["endNs"], 1)
    wall = integer(record["elapsedNs"], 1)
    same(hi - lo, wall, "duration")
    integer(record["processes"], 1)
    integer(record["userUs"])
    integer(record["systemUs"])
    peak = integer(record["peakKiB"], 1)
    need(policy["maxWallNs"] is None or wall <= policy["maxWallNs"], "outer envelope maxWallNs")
    if stop == "rss":
        need(peak > policy["maxPeakKiB"], "no RSS stop")
    else:
        need(policy["maxPeakKiB"] is None or peak <= policy["maxPeakKiB"], "outer envelope maxPeakKiB")
    iv = record["interval"]
    need(type(iv) is list and len(iv) == 2 and lo <= integer(iv[0]) < integer(iv[1]) <= hi,
         "escaped receipt clock")
    return dict(name=job["name"], command=job["command"], receipt=receipt, startNs=lo, endNs=hi)


def attempts(job, spec, row, rules, lock, prior, receipts, earliest):
    """Retain every predecessor. An independent owner may retry only within its approved policy."""
    name = job["name"]
    if name not in rules:
        return cost(row, job, spec, prior, receipts), row, []
    limit = rules[name]
    fields(limit, "attempts retryKiB")
    need(name in lock["eligible"] and job["lane"] == "independent" and len(job["keys"]) == 1,
         "ineligible recovery owner")
    budget = integer(spec["maxPeakKiB"], 1)
    retry = integer(limit["retryKiB"], 1)
    need(budget <= retry <= max(budget, 12288 * 1024), "retry reservation")
    fields(row, "stops final outerKiB")
    stops = row["stops"]
    need(type(stops) is list and len(stops) < integer(limit["attempts"], 1), "retry count")
    end = earliest
    for i, stop in enumerate(stops, 1):
        fields(stop, "status evidence record outerKiB")
        sha(stop["evidence"])
        same(stop["outerKiB"], budget, "stopped reservation")
        status, record = stop["status"], stop["record"]
        need(status in ("rss", "interrupted"), "ineligible retry")
        event = cost(record, job, dict(spec, maxPeakKiB=budget), prior, receipts, i, status)
        need(end <= event["startNs"], "retry overlap")
        end = event["endNs"]
        if status == "rss":
            budget = retry
    same(row["outerKiB"], budget, "retry without RSS stop")
    final = row["final"]
    event = cost(final, job, dict(spec, maxPeakKiB=budget), prior, receipts, len(stops)+1)
    need(end <= event["startNs"], "retry overlap")
    return event, final, stops


def summed(rows):
    """Only outer charges. Wall sum is distinct from union and enclosing span."""
    points = []
    for r in rows:
        points.extend(((r["startNs"], 1), (r["endNs"], -1)))
    active = maximum = last = 0
    durations = Counter()
    for t, delta in sorted(points):
        if active and t > last:
            durations[active] += t - last
        active += delta
        maximum = max(maximum, active)
        last = t
    busy = sum(durations.values())
    sums = {k: sum(r[k] for r in rows) for k in ("elapsedNs", "userUs", "systemUs", "processes")}
    owners = {r["owner"]["name"]: r["owner"]["keys"] for r in rows}
    return dict(owners=len(owners), attempts=len(rows), reservationKeys=sum(map(len, owners.values())),
                **sums, unionNs=busy, extraConcurrentNs=sums["elapsedNs"] - busy,
                simultaneousNs=busy - durations[1], maxConcurrent=maximum,
                activeOwnerNs={str(n): durations[n] for n in sorted(durations)},
                maxOwnerPeakKiB=max(r["peakKiB"] for r in rows))


def approval(pilot, jobs, lock, review, commit, prior):
    """Require live pilot evidence before any member of a reviewed parallel wave."""
    need(pilot is not None, "parallel members require a checked pilot")
    same([pilot[k] for k in ("schema", "status", "acceptance", "newBodyCredits", "review", "revision")],
         ["theseus.b1-overlap/1", "checked-observations", False, 0, review, commit], "pilot scope")
    run, = [j for j in jobs if j["scope"] == "matrix/overlap"]
    same([a["key"] for a in pilot["arms"]], run["keys"], "pilot arms")
    names = [run["name"], "a5-check"]
    need(all(n in prior for n in names), "missing preceding pilot and independent check")
    same(pilot["receipts"], [prior[n]["receipt"] for n in names], "pilot evidence")
    same(pilot["ceiling"], lock["ceiling"], "reviewed concurrency")
    need(integer(pilot["selected"]) in (1, 2, 4, 6) and lock["ceiling"] <= pilot["selected"],
         "excess concurrency")


def account(approved, lock, plan, slots, launch, policy, policy_pin, log, event_pin, *,
            authorization=None, pilot=None):
    """Pure inner reader. Pins here identify previously captured bytes."""
    retry = policy["schema"] == RECOVERY_POLICY
    fields(policy, "schema review mode authorization run clock owners" + (" recovery" if retry else ""))
    same([policy["schema"], policy["review"]], [RECOVERY_POLICY if retry else POLICY, approved["review"]],
         "policy review")
    fields(log, "schema policy run clock startNs endNs attemptsClosed records")
    same([log[k] for k in ("schema", "policy", "run", "clock", "attemptsClosed")],
         [RECOVERY_EVENTS if retry else EVENTS, sha(policy_pin), sha(policy["run"]), sha(policy["clock"]), True],
         "supervisor scope")
    lo, hi = integer(log["startNs"], 1), integer(log["endNs"], 1)
    jobs = schedule(approved, lock, plan, slots, launch)
    widths = Counter(j["wave"] for j in jobs)
    if authorization is None:
        need(policy["authorization"] is None, "missing live comparison authority")
        roles = edit.roles(slots, dict(approved["final"])) if any(
            s["row"] in edit.ARMS for s in slots.values()) else []
        joins = []
    else:
        roles, joins = inserts(approved, lock, plan, slots, authorization, policy["authorization"])
    edit_inputs = {r["key"]: [] if r["key"] == r["owner"] else [r["owner"]] for r in roles}
    runs = [j for j in jobs if j["scope"] == "matrix/overlap"]
    selected_jobs, missing = selected(jobs, policy, joins)
    rules = policy.get("recovery", {})
    need(type(rules) is dict and set(rules) <= {j["name"] for j in selected_jobs}, "unknown recovery owner")
    charged, failed = [], []
    rows = log["records"]
    need(type(rows) is list and len(rows) == len(selected_jobs), "incomplete outer charges")
    stamps, prior, receipts, buckets = {}, {}, set(), defaultdict(list)
    bound, pilot_required = lo, False
    need(len(runs) == 1, "pilot roster")
    pilot_inputs = {runs[0]["name"]: [], "a5-check": [runs[0]["name"]]}

    def batch(item):
        j = item[0]
        return j["wave"], j["name"] if j["scope"] == "edit-join" else None

    matches = zip(selected_jobs, policy["owners"], rows, strict=True)
    for (wave, join), members in groupby(matches, key=batch):
        if widths[wave] > 1 and not pilot_required:
            approval(pilot, jobs, lock, approved["review"], plan["commit"], prior)
            pilot_required = True
        right = bound
        for job, spec, row in members:
            name = job["name"]
            if name in edit_inputs:
                same(spec["reads"], edit_inputs[name], "edit owner visibility")
                same(row["receipt"], row["stdout"], "measurement output")
            if name in pilot_inputs:
                same(spec["reads"], pilot_inputs[name], "pilot visibility")
            event, row, stops = attempts(job, spec, row, rules, lock, prior, receipts, bound)
            failed.extend(stops)
            for stop in stops:
                charged.append(stop["record"])
                buckets[job["scope"]].append(stop["record"])
            charged.append(row)
            need(bound <= event["startNs"] and event["endNs"] <= hi, "outer wave overlap or escaped clock")
            right = max(right, event["endNs"])
            prior[name] = event
            # Some readers bind a narrower driver interval. Never infer it from a path.
            iv = row["interval"]
            if not join:
                stamps[name] = dict(sha256=event["receipt"], command=job["command"], exit=0,
                                    startNs=iv[0], endNs=iv[1])
            buckets[job["scope"]].append(row)
        bound = right
    if not pilot_required and (policy["mode"] == "full" or pilot is not None):
        approval(pilot, jobs, lock, approved["review"], plan["commit"], prior)
        pilot_required = True
    ledger = None
    if joins:
        nxt = authorization["beforeWave"]
        start = min(prior[j["name"]]["startNs"] for j in jobs if j["wave"] == nxt)
        ledger = dict(schema="theseus.b1-edit-events/1", authorization=policy["authorization"],
                      measured=[prior[r["key"]] for r in roles], joins=[prior[j["name"]] for j in joins],
                      nextWave=dict(wave=nxt, startNs=start))
    total = summed(charged)
    return dict(schema="theseus.b1-barrier/2", status=policy["mode"] + "-outer-only", stops=failed,
                review=approved["review"], policy=policy_pin, events=sha(event_pin), run=policy["run"],
                clock=policy["clock"], historicalReferences=len(approved["historical"]), historicalCredits=0,
                acceptance=False, newBodyCredits=0, missingKeys=missing, missingJoinCount=20-len(joins),
                pilotRequired=pilot_required, spanNs=hi-lo, idleNs=hi-lo-total["unionNs"], total=total,
                scopes={k: summed(v) for k, v in buckets.items()}, stamps=stamps, editLedger=ledger)


def check(approved, review, plan, policy, policy_pin, events, event_pin, *,
          authorization=None, pilot=None):
    """Use a live coverage.check result and trusted external SHA-256 pins."""
    lock = capture(review, approved["review"])
    doc = capture(plan, lock["plan"])
    scope = capture(policy, policy_pin)
    log = capture(events, event_pin)
    # Read the launch policy and its two fixed children only from the trusted code root.
    launch = capture(c.HERE / "baseline-policy.json", c.LAUNCH)
    matrix, panel = (capture(c.HERE / f, launch["preservation"][f]) for f in (c.MATRIX, c.PANEL))
    slots, _ = c.inventory(matrix, panel, lock["decisions"])
    return account(approved, lock, doc, slots, launch["launch"], scope, policy_pin, log, event_pin,
                   authorization=authorization, pilot=pilot)
