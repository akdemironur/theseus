"""Reconcile live independent observations at a public checkpoint. This is not a stage launcher."""
from dataclasses import dataclass
from collections import Counter
from pathlib import Path
import json

import b1_stress as stress

from b1_barrier import integer, sha, same
from b1_coverage import fields, key, need, digest

SCHEMA = "theseus.b1-checkpoint/1"


@dataclass(frozen=True)
class Checked:
    """Only a trusted adapter may supply these fields after its independent reader succeeds."""
    owner: str
    stamp: dict
    reader: str
    result: dict
    children: list


@dataclass(frozen=True)
class Context:
    """In-memory handoffs. Never construct from the claimant's checkpoint archive."""
    approved: dict          # b1_coverage.check
    table: dict             # b1_resolver.resolve with plan
    barrier: dict           # b1_barrier.check, projection ending at this cut
    observations: list      # Checked owners with all due slots, in wave order
    historical: dict        # independently checked preservation reference, never a B1 measurement
    supplemental: dict      # separately authenticated phase-end policy and observations
    previous: dict = None   # immediate prior successful check, never a summary read from disk
    edits: dict = None      # b1_edit_review.supported at phase 11


def schedule(context, src, job):
    """Outer times and stopped attempts have already gone through b1_barrier.account."""
    approved, table, outer = context.approved, context.table, context.barrier
    pin = sha(approved["review"])
    same([approved["schema"], approved["status"]], ["theseus.static-coverage/1", "planning-only"], "coverage")
    same([table[k] for k in ("status", "review", "source", "conflicts", "execution", "acceptance")],
         ["reviewed-static", pin, src["commit"], [], False, False], "resolver authority")
    same([outer[k] for k in ("schema","status","review","acceptance","historicalCredits","newBodyCredits")],
         ["theseus.b1-barrier/2","projection-outer-only",pin,False,0,0], "outer barrier")
    for f in ("policy", "events", "run", "clock"):
        sha(outer[f])
    name, = job["keys"]
    routes = dict(approved["final"])
    need(len(routes) == len(approved["final"]), "aliased reservation")
    cut = integer(routes[name]["wave"], 1)
    same([k for k, r in routes.items() if r["wave"] == cut], [name], "serial checkpoint")
    same(outer["missingKeys"], [k for k,r in routes.items() if r["wave"] > cut], "barrier coverage")
    wanted = [k for k,r in routes.items() if r["wave"] <= cut and r["ordinal"] == 0]
    stamps = outer["stamps"]
    same(list(stamps), wanted, "prefix order")
    owners = {e["owner"]: e for e in table["jobs"]}
    need(len(owners) == len(table["jobs"]) and not (set(owners) & set(table["unresolved"])),
         "unresolved owner alias")
    seen, names, outputs, ids = set(), {}, set(), set()
    end = latest = wave = 0
    for k in wanted:
        stamp, route = stamps[k], routes[k]
        fields(stamp, "command startNs endNs exit sha256")
        same([stamp["exit"], stamp["command"]], [0, sha(route["command"])], "owner stamp")
        if route["wave"] != wave:
            need(route["wave"] > wave, "wave order")
            end, wave = latest, route["wave"]
        need(end <= integer(stamp["startNs"],1) < integer(stamp["endNs"],1), "owner interval")
        latest = max(latest, stamp["endNs"])
        need(sha(stamp["sha256"]) not in seen and route["output"] not in outputs
             and stamp["command"] not in ids, "aliased receipt, command or output")
        seen.add(stamp["sha256"])
        outputs.add(route["output"])
        ids.add(stamp["command"])
        need(k in owners, "prefix has unresolved owner " + k)
        e = owners[k]
        actual = e["job"]
        same([e["digest"], e["owner"], e["keys"], e["wave"], key(actual)],
             [stamp["command"], k, actual["keys"], wave, stamp["command"]], "resolver binding")
        for ordinal, child in enumerate(e["keys"]):
            r = routes[child]
            same([r["command"],r["output"],r["wave"],r["ordinal"]],
                 [stamp["command"],actual["output"],wave,ordinal], "ordered owner projection")
            need(child not in names and child not in table["unresolved"], "duplicate or unresolved slot")
            names[child] = k
    same(owners[name]["job"], job, "this checkpoint")
    need(owners[name]["handler"] == "checkpoint", "checkpoint handler")
    for stop in outer["stops"]:
        raw = stop["record"]
        need(raw["owner"]["name"] in stamps and sha(raw["receipt"]) not in seen, "stop identity")
        seen.add(raw["receipt"])
    return owners, names, stamps, seen


def preservation(historical, authority, item, revision):
    """Reference the separately validated historical closure. No old artifact is opened here."""
    k, slot = item
    same([authority["preserve"]["slot"], authority["preserve"]["policy"]], [k, key(slot)], "B0 reference")
    same([historical[k] for k in ("revision","policy","status","credits")],
         [revision, key(authority), "checked-observations", 0], "historical scope")
    expected = [*authority["preserve"]["requires"], "preserve"]
    same([n for n,_ in historical["receipts"]], expected, "historical coverage")
    need(len(expected) == len(set(expected)) == len(authority), "historical inventory")
    ids = {sha(pin) for _,pin in historical["receipts"]}
    need(len(ids) == len(expected), "aliased historical evidence")
    return ids


# Single-slot readers exporting the named maps from b1_projection.Adapter.check
# or its equivalent. Use the resolver and the reservation, never result shape,
# to select this contract. A paired promotion needs its own reviewed reader.
PROJECTION_PROTOCOLS = dict.fromkeys("""
    certificate saturate prefix protected map counters physical plan binding lowering
    specialize normalize join pure cleanup recovery loop-cleanup active recurrence
    transport match extract structural wand views matcher-adapter operators mixed
    adapter refine potential composition-law algorithm record-loop record-map record-reuse
""".split(), "compare")
PROJECTION_PROTOCOLS.update({"controls": "single", "record-change": "ordered"})
PROJECTION_READERS = {"b1_" + row.replace("-", "_") + ".check": row for row in PROJECTION_PROTOCOLS}


def projection_child(slot):
    """Canonical supervisor handoff for one complete named projection."""
    row = slot["row"]
    need(row in PROJECTION_PROTOCOLS and slot["protocol"] == PROJECTION_PROTOCOLS[row]
         and slot["condition"] is None, "unsupported projection")
    return dict(key="slot/"+sha(slot["slot"]), policy=key(slot), disposition="checked",
                evidence=["observed"], controls=[[n, ["controls", n]] for n in slot["controls"]],
                replay=[[n, ["endpoints", n]] for n in slot["replay"]])


def require_projection(obs, entry, slots):
    """Bind role selectors to the independently read maps and the observations backing them."""
    row = PROJECTION_READERS.get(entry["reader"])
    if row is None:
        for k in entry["keys"]:
            s = slots.get(k)
            need(not s or s["row"] not in PROJECTION_PROTOCOLS
                 or s["protocol"] != PROJECTION_PROTOCOLS[s["row"]], "missing projection reader")
        return
    slot = slots.get(entry["owner"])
    need(slot is not None and slot["row"] == row == entry["handler"], "wrong projection owner")
    child = projection_child(slot)
    same([entry["keys"], obs.children], [[child["key"]], [child]], "named projection paths")
    result = obs.result
    same([result.get(k) for k in ("slot", "status", "observation", "missingRoles", "acceptance", "newBodyCredits")],
         [slot, row+"-projection", sha(obs.stamp["sha256"]), [], False, 0], "named projection receipt")
    need(type(result.get("observed")) is dict and result["observed"], "missing projection observations")
    for field, labels in (("controls", slot["controls"]), ("endpoints", slot["replay"])):
        roles = result.get(field)
        need(type(roles) is dict and roles and len(roles) == len(labels) and set(roles) == set(labels),
             "projection role inventory")
        # Two roles may reference the same declaration. Their paths remain distinct.
        for value in roles.values():
            names = value if type(value) is list else [value]
            need(names and all(type(n) is str and n.strip() for n in names), "invalid projection target")


def pointer(result, path):
    """A role is a reference into the actual verified result, never its own success flag."""
    need(type(path) is list and path, "missing evidence path")
    node = result
    for step in path:
        if type(node) is dict:
            need(type(step) is str and step in node, "missing verified field")
        else:
            need(type(node) is list and type(step) is int and 0 <= step < len(node), "missing verified row")
        node = node[step]
    need(type(node) in (str, dict, list) and node, "empty evidence")
    return key([path,node])


def roles(required, refs, result):
    same([n for n,_ in refs], required, "control or replay role coverage")
    return [[n,pointer(result, path)] for n,path in refs]


@dataclass(frozen=True)
class _Stress(Checked):
    """In-memory projection of one whole-series check. The digest guards against later mutation."""
    seal: str


def _stress_child(s, row):
    stop = row["status"] == "proof-timeout"
    child = dict(key=row["key"], policy=key(s), evidence=["observed"],
                 disposition="stopped" if stop else "checked", controls=[], replay=[])
    if stop:
        same([s["row"],s["case"],s["size"],row["peakComplete"]],
             ["stress-prefix","failed-body",16,False], "stress censor scope")
        need(not any(k in row for k in ("wrongResultRejected","audit","terms","closure","replayed","compared")),
             "proof timeout with later credit")
        return child
    same([row["status"],row["wrongResultRejected"]], ["proved",True], "completed stress checks")
    child["controls"] = [["proof:wrong-result",["observed","terms","roots","Stress.wrong"]],
                         ["audit:missing-expected-root",["observed","audit","missingRejected"]]]
    # Layout and term owners are checked by stress.observe.scan. Some roles share a theorem.
    # Queue closes the operations at link time. Prefix includes the cleanup in caller.
    operation = {"stress-branches":"provider","stress-prefix":"caller"}.get(s["row"],"linked")
    plan = stress.PLANS[s["row"].removeprefix("stress-")] if s["arm"] == "lazy" else "Proof"
    child["replay"] = [["plan",["observed","terms","modules",plan]]] + [
        [role,["observed","terms","roots","Stress."+root]]
        for role,root in (("operation",operation),("client","caller"),("link","linked"),
                          ("adequacy","safe"),("witness","witness"))]
    return child


def stress_readings(root, src, slots, commands, pin, signed, outer):
    """Use authenticated inner monitor stamps and a live barrier, never a supplied stress summary."""
    need(Path(stress.__file__).resolve() == Path(__file__).resolve().with_name("b1_stress.py"),
         "shadowed stress reader")
    same(sha(pin), outer["review"], "stress barrier review")
    report = stress.check(root, src, slots, commands, pin, signed)
    series = key(report)
    readings = {}
    for row, inner in zip(report["observations"], signed, strict=True):
        k = row["key"]
        stamp = outer["stamps"][k]
        # The collecting owner completed. The separately sealed inner proof may have timed out.
        stop = row["status"] == "proof-timeout"
        same(inner, dict(command=stamp["command"],startNs=stamp["startNs"],endNs=stamp["endNs"],
                        exit=-9 if stop else 0, status=row["status"],sha256=stamp["sha256"]),
             "stress monitor and barrier")
        same([row["receipt"],row["review"],stamp["exit"]], [stamp["sha256"],pin,0], "stress receipt")
        child = _stress_child(slots[k], row)
        result = dict(series=series, observed=row, monitor=inner)
        readings[k] = _Stress(k,stamp,"b1_stress.check",result,[child],key([stamp,result,child]))
    same(list(readings), [k for k in outer["stamps"] if k in readings], "stress barrier order")
    return report, readings


def _stress_owner(obs, entry, slots, review):
    name = entry["owner"]
    need(isinstance(obs, _Stress), "missing checked stress series")
    same([entry["handler"],entry["reader"],entry["keys"]], ["stress","b1_stress.check",[name]],
         "stress controller")
    row = obs.result["observed"]
    same([row["key"],row["receipt"],row["review"]], [name,obs.stamp["sha256"],sha(review)],
         "stress key, receipt or review")
    child = _stress_child(slots[name], row)
    same(obs.children, [child], "stress disposition and roles")
    same(obs.seal, key([obs.stamp,obs.result,child]), "changed stress reading")
    s = slots[name]
    used = child["disposition"] == "checked"
    bound = dict(owner=name,ordinal=0,receipt=obs.stamp["sha256"],policy=key(s),
                 status=child["disposition"],result=key(obs.result),
                 evidence=pointer(obs.result,child["evidence"]),
                 controls=roles(s["controls"] if used else [],child["controls"],obs.result),
                 replay=roles(s["replay"] if used else [],child["replay"],obs.result))
    if not used:
        bound["outstanding"] = dict(reason="proof-timeout",controls=list(s["controls"]),replay=list(s["replay"]))
    return {name:bound}


def checked_owner(observation, entry, stamps, slots, pilot, review=None):
    name, keys = entry["owner"], entry["keys"]
    need(isinstance(observation, Checked), "independent owner result")
    same([observation.owner,observation.stamp,observation.reader],
         [name,stamps[name],entry["reader"]], "trusted owner reader")
    if entry["reader"] == "b1_stress.check" or any(slots[k]["row"].startswith("stress-") for k in keys):
        return _stress_owner(observation, entry, slots, review)
    result = observation.result
    need(type(result) is dict and result and not result.get("missingRoles") and result.get("complete",True) is True
         and not result.get("failed") and not result.get("failures") and not result.get("proofTimeouts")
         and result.get("acceptance", False) is False and result.get("exit", 0) == 0,
         "incomplete or failed result")
    receipt = stamps[name]["sha256"]
    need(result.get("status") not in ("failed","error","proof-timeout","incomplete","blocked"),
         "unsuccessful terminal status")
    if isinstance(result.get("observation"), str):
        same(result["observation"], receipt, "reader receipt")
    if "slot" in result and type(result["slot"]) is dict:
        same(result["slot"], slots[name], "single result slot")
    if name == pilot[0]:
        same([result["schema"], result["status"], result["receipts"]],
             ["theseus.b1-overlap/1", "checked-observations", [stamps[n]["sha256"] for n in pilot]],
             "A5 release")
        same([a["key"] for a in result["arms"]], keys, "pilot arms")
    require_projection(observation, entry, slots)
    same([row["key"] for row in observation.children], keys, "verified subobservations")
    bound, unique = {}, set()
    for i, (k, r) in enumerate(zip(keys,observation.children,strict=True)):
        s = slots[k]
        fields(r, "key policy disposition evidence controls replay")
        same(r["policy"], key(s), "exact case, role and trial")
        state = "checked"
        if s["row"] == "overlap":
            arm = result["arms"][i]
            same(arm["arm"], s["arm"], "pilot arm")
            need(arm["status"] in ("observed","stopped"), "pilot status")
            if arm["status"] == "stopped":
                state = "not-started"
        elif s["condition"] is not None:
            need(s["row"] == "shadow" and s["case"] == "identical", "unexpected guard")
            same(result["status"], "checked-shadow", "shadow decision")
            same(result["a5"], [stamps[n]["sha256"] for n in pilot], "A5 precondition")
            skipped = result["conditional"]
            same(skipped["skipped"], keys, "conditional short circuit")
            w = skipped["witness"]
            same([w["condition"],w["triggered"],w["fallbackExecutions"],w["credits"]],
                 [s["condition"],False,0,0], "conditional decision")
            state = "guard-not-triggered"
        same(r["disposition"], state, "disposition")
        used = state == "checked"
        identity = pointer(result, r["evidence"])
        need(identity not in unique, "aliased subobservations")
        unique.add(identity)
        bound[k] = dict(owner=name, ordinal=i, receipt=receipt, policy=key(s), status=state,
                        result=key(result), evidence=identity,
                        controls=roles(s["controls"] if used else [], r["controls"], result),
                        replay=roles(s["replay"] if used else [], r["replay"], result))
    return bound


def maintenance(outer, edits, due, stamps):
    """Only the supported review binds all measured parents, preparations and joins together."""
    ledger = outer["editLedger"]
    need(edits is not None and ledger is not None and outer["missingJoinCount"] == 0, "late edit review")
    series = edits["series"]
    same([edits["schema"],edits["review"],series["schema"],series["review"],series["authorization"],
          series["nextWave"]], ["theseus.b1-edit-consumption/1",outer["review"],"theseus.b1-edit-review/1",
                               outer["review"],ledger["authorization"],ledger["nextWave"]], "edit scope")
    names = [m["name"] for m in ledger["measured"]]
    for event in ledger["measured"]:
        stamp = stamps[event["name"]]
        need(event["startNs"] <= stamp["startNs"] < stamp["endNs"] <= event["endNs"], "edit clock")
        same(event["command"], stamp["command"], "edit owner binding")
    same(sorted(names), sorted(k for k,s in due.items() if s["row"] in ("edit", "reuse")), "edit arms")
    same([m["receipt"] for m in ledger["measured"]], [stamps[n]["sha256"] for n in names], "edit receipts")
    measured = series["measured"]
    same([(r["key"], r["supervisor"]) for r in measured["ledger"]],
         [(n,stamps[n]["sha256"]) for n in names], "measurement identities")
    expected = [(r["key"], a["mode"]) for r in measured["ledger"] for a in r["preparation"]]
    same([(r["slot"],r["mode"]) for r in edits["consumed"]], expected, "actual preparations")
    same([len(names),len(ledger["joins"]),len(series["semantic"]),len(set(expected)),len(expected),
          measured["baselines"]], [100,20,20,60,60,40], "full comparison")
    grouped = {}
    for n in names:
        s = due[n]
        grouped.setdefault((s["row"],s["trial"],s["output"]), []).append([n,stamps[n]["sha256"]])
    for (ident, pins), checked, raw in zip(grouped.items(), series["semantic"], ledger["joins"], strict=True):
        group = dict(zip(("row","trial","output"),ident))
        same([checked["schema"],checked["group"],checked["acceptance"],checked["policy"]],
             ["theseus.b1-edit-join/1",group,False,raw["command"]], "comparison group")
        same([[x["slot"],x["receipt"]] for x in checked["arms"]], pins, "consumed arm identities")
        # warm/trial.py encode, independently reproduced.
        data = (json.dumps(checked, sort_keys=True, indent=2, allow_nan=False)+"\n").encode()
        same([raw["receipt"],raw["name"]], [digest(data), "join-"+key(group)], "comparison bytes")
        need(raw["startNs"] <= checked["clock"]["startNs"] < checked["clock"]["endNs"] <= raw["endNs"],
             "semantic comparison interval")
    return dict(review=key(edits), joins=[sha(r["receipt"]) for r in ledger["joins"]],
                positiveMedians=measured["counters"]["editMediansPositive"])


def requests(matrix, panel, expanded):
    """Typed phase-end obligations. The authorized plan binds affected roots and all actual execution IDs."""
    cases = [s for s in expanded["slots"] if s["row"] != "preserve"]
    groups = list(dict.fromkeys(s["row"] for s in cases))
    names = list(dict.fromkeys(s["case"] for s in cases))
    need(len(panel["cases"]) == 27 and len({key(c) for c in panel["cases"]}) == 27, "fixed panel")
    needed = {"deterministic": groups, "panel": panel["cases"], "neighbors": names,
              "seeded-proofs": groups, "eligible-differential": groups, "fresh": groups,
              "isolated-replay": groups}
    for row in matrix["mandatoryTheorems"]:
        if row in groups:
            needed["theorem/"+row] = [s["slot"] for s in cases if s["row"] == row]
    if expanded["checkpoint"] == 11:
        shared = matrix["sharedTrial"]
        need(set(shared) <= set(groups), "missing shared experiment")
        needed["shared"] = [s["slot"] for s in cases if s["row"] in shared]
        needed["freeze-preparation"] = ["public-library", "public-inputs", "candidate", "fallback", "choice-rule",
            "public-manifest", "isolated-installation", "selection", "client-generation", "link", "replay",
            "integrated-edit", "fallback-reproduction", "limitations"]
    return needed


def phase_end(matrix, panel, expanded, supplement, context, seen, after, before):
    """Match an independently reviewed supplemental policy to checked results, once per execution."""
    specs, records = supplement["policy"], supplement["checked"]
    same(key(specs), sha(supplement["pin"]), "phase-end authority")
    expected = requests(matrix, panel, expanded)
    scope = dict(review=context.approved["review"], run=context.barrier["run"], clock=context.barrier["clock"],
                 checkpoint=expanded["checkpoint"], revision=context.table["source"], matrix=expanded["matrix"])
    same(specs["scope"], scope, "phase-end scope")
    same(specs["requests"], expected, "phase-end requirements")
    plan = specs["jobs"]
    need(plan and len(plan) == len(records), "phase-end owner count")
    labels, assigned, physical, denominators = set(), set(), [], Counter()
    prior = context.previous["supplements"].values() if context.previous else []
    for carry in prior:
        labels.update(r["owner"] for r in carry["records"])
    reserved = dict(context.approved["final"])
    commands = {r["command"] for r in reserved.values()}
    outputs = {r["output"] for r in reserved.values()}
    for carry in prior:
        outputs.update(r["output"] for r in carry["records"])
        commands.update(r["command"] for r in carry["records"])
    for j, actual in zip(plan, records, strict=True):
        fields(j, "name keys command output reader profile visibility inputs")
        need(j["name"] and j["reader"] and j["keys"] and j["output"] and
             j["name"] not in labels and j["name"] not in reserved and
             j["output"] not in outputs and j["command"] not in commands, "phase-end owner")
        labels.add(j["name"])
        outputs.add(j["output"])
        commands.add(j["command"])
        for tag in ("command","profile","visibility","inputs"):
            sha(j[tag])
        fields(actual, "job stamp result startNs endNs costs")
        same(actual["job"], key(j), "supplement binding")
        stamp, result = actual["stamp"], actual["result"]
        fields(stamp,"command startNs endNs exit sha256")
        same([stamp["command"],stamp["exit"]], [j["command"],0], "supplement execution")
        lo, hi = integer(actual["startNs"],1), integer(actual["endNs"],1)
        need(after <= lo <= integer(stamp["startNs"],1) < integer(stamp["endNs"],1) <= hi <= before,
             "phase-end window")
        digest = sha(stamp["sha256"])
        need(digest not in seen, "supplemental receipt alias")
        seen.add(digest)
        costs = actual["costs"]
        for label in ("userUs","systemUs","peakKiB"):
            integer(costs[label], int(label=="peakKiB"))
        same(costs["elapsedNs"], hi-lo, "supplement elapsed")
        same([result["status"],result["missing"],result["failed"]], ["checked-observations",[],[]],
             "incomplete phase-end result")
        same([claim["key"] for claim in result["items"]], j["keys"], "supplemental keys")
        for item in result["items"]:
            name, idx = item["key"]
            need(name in expected and type(idx) is int and 0 <= idx < len(expected[name])
                 and (name,idx) not in assigned, "wrong or repeated phase-end obligation")
            assigned.add((name,idx))
            same(item["target"], expected[name][idx], "phase-end target")
            need(item["disposition"] in ("checked","inapplicable") and
                 (item["disposition"] == "checked" or name in ("eligible-differential","fresh","seeded-proofs")),
                 "phase-end evidence unavailable")
            if item["disposition"] == "inapplicable":
                need(item["reason"].strip(), "missing applicability decision")
            else:
                denominators[name] += 1
            sha(item["evidence"])
        after = hi  # supplemental checkpoints use serial, independently metered executions
        physical.append(dict(startNs=lo, endNs=hi, owner=j["name"], output=j["output"], command=j["command"], observed=digest,
                             proof=key(result), costs=costs))
    same(len(assigned), sum(map(len,expected.values())), "phase-end coverage")
    need(set(denominators)==set(expected), "no evidence for a phase-end family")
    for f in ("owner","output","command","observed"):
        need(len({r[f] for r in physical}) == len(physical), "aliased phase-end "+f)
    return dict(plan=supplement["pin"], records=physical, subjects=dict(denominators))


def reconcile(src, job, matrix, panel, expanded, evidence, context):
    """Fold this inclusive prefix only after independent checks. No success from the command alone."""
    need(isinstance(context, Context), "independent context")
    outer, approved = context.barrier, context.approved
    phase = expanded["checkpoint"]
    checkpoints = matrix["schedule"]["checkpoints"]
    name = f"checkpoint-{phase}"
    same(job["keys"], [name], "phase identity")
    owners, names, stamps, seen = schedule(context, src, job)
    first = outer["stamps"][name]
    same(expanded["matrix"], key(matrix), "matrix identity")
    expected_roots = [("" if g in ("counted callback","cursor and drain") else "Theseus.Applications.")+n
                      for g, items in panel["companions"].items() for n in items]
    same(evidence["roots"], expected_roots, "companion observations")
    due = {"slot/"+s["slot"]: s for s in expanded["slots"]}
    need(len(due) == len(expanded["slots"]), "duplicate slot")
    preserved, = [k for k,s in due.items() if s["row"]=="preserve"]
    refs = preservation(context.historical, approved["historical"], (preserved,due.pop(preserved)), matrix["launch"])
    need(not seen & refs, "historical evidence re-used")
    seen.update(refs)
    need(set(due) <= names.keys(), "missing due evidence")
    selected = {names[k] for k in due}
    ordered = [k for k in stamps if k in selected]
    need(len(ordered) == len(context.observations), "matrix observation count")
    overlap, = [n for n in ordered if due[n]["row"]=="overlap"]
    pilot = [overlap, "a5-check"]
    need(outer["pilotRequired"] is True and stamps[overlap]["endNs"] <= stamps["a5-check"]["startNs"],
         "missing or late overlap check")
    results = {}
    for n, obs in zip(ordered,context.observations,strict=True):
        entry = owners[n]
        need(set(entry["keys"]) <= due.keys(), "split grouped observation")
        policies = [dict(policy=key(due[k]),lane=due[k]["lane"],revision=src["commit"]) for k in entry["keys"]]
        same([entry["job"][k] for k in ("policy","lane","revision","condition")],
             [key(policies),due[n]["lane"],src["commit"],due[n]["condition"]], "matrix descriptor")
        results.update(checked_owner(obs, entry, stamps, due, pilot, approved["review"]))
        if n == overlap:
            same([obs.result["revision"],obs.result["review"]], [src["commit"],approved["review"]], "pilot identity")
    need(len({o.result["series"] for o in context.observations if isinstance(o,_Stress)}) <= 1,
         "mixed stress series")
    same(sorted(results),sorted(due),"matrix coverage")
    # Preserve matrix order even when an earlier declared experiment fell due at a later phase.
    results = {k:results[k] for k in due}
    binding = dict(review=approved["review"], run=outer["run"], clock=outer["clock"], revision=src["commit"],
                   tree=src["tree"], matrix=key(matrix), historical=key(context.historical))
    previous = context.previous
    prior_keys = [f"checkpoint-{k}" for k in checkpoints[:checkpoints.index(phase)]]
    after, prior, companions, supplements = 1, {}, {}, {}
    if prior_keys:
        need(previous is not None, "missing preceding checkpoint")
        prev = prior_keys[-1]
        same([previous["schema"],previous["status"],previous["name"],previous["observation"]],
             [SCHEMA,"checked-observations",prev,stamps[prev]["sha256"]], "preceding checkpoint")
        same({f:previous[f] for f in binding}, binding, "changed checkpoint authority")
        prefix = list(stamps)[:list(stamps).index(prev)+1]
        same(previous["stamps"], {k:stamps[k] for k in prefix}, "changed earlier stamps")
        same(previous["stops"], [x for x in outer["stops"] if x["record"]["owner"]["name"] in prefix],
             "changed earlier stops")
        after = stamps[prev]["endNs"]
        prior = previous["observations"]
        prior_phase = previous["checkpoint"]
        same(prev, f"checkpoint-{prior_phase}", "previous phase")
        rows = {r["id"] for r in matrix["rows"] if r.get("due",r["phase"]) <= prior_phase}
        same(prior, {k:r for k,r in results.items() if due[k]["row"] in rows}, "stale carried obligations")
        companions.update(previous["companions"])
        supplements.update(previous["supplements"])
        same(list(supplements), prior_keys, "preceding phase-end obligations")
        same(list(companions), prior_keys, "preceding companion order")
        same(companions, {k:expected_roots for k in prior_keys}, "previous companion coverage")
        for previous_report in supplements.values():
            for r in previous_report["records"]:
                need(sha(r["observed"]) not in seen, "previous supplemental alias")
                seen.add(r["observed"])
    else:
        need(previous is None, "unexpected previous checkpoint")
    comparison = None
    if phase == 11:
        comparison = maintenance(outer, context.edits, due, stamps)
        joins = set(comparison["joins"])
        need(len(joins)==20 and not seen & joins, "aliased comparison")
        seen.update(joins)
    else:
        need(context.edits is None, "premature late evidence")
    supplements[name] = phase_end(matrix,panel,expanded,context.supplemental,context,seen,after,first["startNs"])
    companions[name] = evidence["roots"]
    return dict(schema=SCHEMA, status="checked-observations", **binding, name=name, checkpoint=phase,
                observation=first["sha256"], command=first["command"], stamps=stamps, stops=outer["stops"],
                events=outer["events"], policy=outer["policy"], observations=results,
                firstObserved=[k for k in results if k not in prior], carried=[k for k in results if k in prior],
                dispositions=dict(Counter(r["status"] for r in results.values())), comparison=comparison,
                companions=companions, supplements=supplements, companionEvidence=evidence,
                previous=key(previous) if previous else None, futureKeys=outer["missingKeys"],
                cumulative=outer["total"], spanNs=outer["spanNs"], idleNs=outer["idleNs"],
                freeze=None, defaultDecision=None, economicCredit=None,
                acceptance=False, historicalCredits=0, newBodyCredits=0)
