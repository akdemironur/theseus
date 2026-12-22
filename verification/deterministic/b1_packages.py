"""Read the four source-package observations required before the B1 workflow.

The caller first verifies the review, resolves the requested package slot in
that review and supplies its exact job and authenticated before row. No launch.
"""
from collections import Counter
import os
from pathlib import Path
import re
import sys

BASE = Path("verification/deterministic")
SELF = BASE / "b1_packages.py"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as coverage
import b1_sdk as sdk
from b1_coverage import key, need
from development import workflow as w
from development.workflow import digest, same

c = w.c
occurrences = sdk.local_reader("occurrences")
SCHEMA = "theseus.b1-source-package/2"
ORDER = {"install-a": ["A"], "install-b": ["B"],
         "install-ab": ["A", "B", "Both"], "install-ba": ["B", "A", "Both"]}
# The numeric readings below refer to these reviewed equivalences.
RESULTS = {
    "A": ("AccumulatorResults", "59b2176fdf6006a100a8c3176a72fdca7c3441c72bdec32fe6e678f3484ce57b"),
    "B": ("OwnerResults", "8bcc335c5d04a7f6be373552fd5757b002016e96c89394ee77a4030a9b829e5a"),
    "Both": ("CombinedResults", "cf01341514fb056d53d921079d5a08a7649b0030d412e9ea82527a93c8c18a06"),
}
NORMAL = {
    "install-a": [(f"Accumulator.Client.{a}{v}_exact", f"Pair.client{a.title()}{v}", n)
                  for a, n in [("step", 4), ("refuse", 10)] for v in ["A", "Alternative"]],
    "install-b": [("Owner.transfer_exact", "Pair.clientTransferB", 12),
                  ("Owner.recover_exact", "Pair.clientRecoverB", 18)],
    "install-ab": [("Combined.exactAB", "Pair.clientAB", 7)],
    "install-ba": [("Combined.exactBA", "Pair.clientBA", 7)],
}


def steps(folder, case):
    """Only create runs at the producer. All consumers use the restricted source SDK."""
    consumer = folder.parent / sdk.SOURCE
    env = w.environment()
    prefix = c.canonical(c.default_prefix())
    worker = dict(env, LEAN_PATH=os.pathsep.join(map(str, sdk.roots(consumer, prefix))))
    lean = ["lean", "-j1", "--run"]
    names = ORDER[case]
    project, build = str(folder / "project"), str(folder / "build")
    for name in names:
        recipe = str(BASE / "packages" / (name + ".json"))
        yield "create-" + name, w.ROOT, env, [
            "lake", "env", *lean, w.SOURCE, "create", recipe, str(folder / "bundles" / name)]
    for name in names:
        yield "install-" + name, consumer, worker, [
            *lean, w.SOURCE, "install", str(folder / "bundles" / name), project]
    yield "verify", consumer, worker, [*lean, w.SOURCE, "verify", project, names[-1], build]
    yield "occurrences", consumer, worker, [*lean, str(sdk.OBSERVER), build]


def streams(folder, name):
    if name == "occurrences":
        return folder / "occurrences.json", folder / "occurrences.stderr"
    log = folder if name == "verify" else folder / "setup" / name
    return log / "stdout", log / "stderr"


def approved_slot(slot):
    need(slot["row"] == "packages" and slot["arm"] == "source-package"
         and slot["case"] in ORDER, "expected source-package slot")
    matrix = coverage.policies()[1]
    row, = [r for r in matrix["rows"] if r["id"] == "packages"]
    candidates = coverage.slots(dict(matrix, rows=[row]), ["packages"])
    matches = [s for s in candidates if s["slot"] == slot["slot"]]
    same(matches, [slot], "package slot")


def local_sources(src, target):
    need(Path.cwd() == w.ROOT == c.ROOT and Path(__file__).absolute() == w.ROOT / SELF
         and Path(sdk.__file__).resolve() == w.ROOT / sdk.SELF
         and Path(occurrences.__file__).resolve() == w.ROOT / w.AUDIT / "occurrences.py"
         and Path(c.__file__).resolve() == w.ROOT / w.AUDIT / "check.py"
         and occurrences.c is c, "wrong local package reader")
    for f in [SELF, sdk.SELF, w.SELF, w.AUDIT / "check.py", w.AUDIT / "occurrences.py",
              w.AUDIT / "Occurrences.lean", *c.PINS,
              *(BASE / "packages" / (n + ".json") for n in c.GROUPS[target])]:
        same(digest(w.ROOT / f), src["files"][str(f)]["sha256"], "package source " + str(f))


def bind(root, src, slot, fresh=False):
    """Regenerate the single-key package job. Refuse Lake comparison slots."""
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(w.ROOT)
         and not any(ch in str(root) for ch in ":\n\r\\"), "external job root")
    approved_slot(slot)
    case = slot["case"]
    local_sources(src, ORDER[case][-1])
    output = "pkg-" + case + "-" + slot["slot"]
    folder = root / output
    need(not fresh or not os.path.lexists(folder), "package output already exists")
    (_, _, env, argv), = [row for row in steps(folder, case) if row[0] == "verify"]
    obligation = dict(policy=key(slot), lane="serial", revision=src["commit"])
    return dict(keys=["slot/" + slot["slot"]], lane="serial", revision=src["commit"],
                condition=None, policy=key([obligation]), output=output, env=env, argv=argv)


def supervisor(folder, case, job, review, lo, hi, records, sdk_pin):
    """Reconstruct the complete successful receipt from clocks, streams and trees."""
    need(re.fullmatch("[0-9a-f]{64}", review) and type(lo) is type(hi) is int and 0 < lo < hi,
         "invalid review or interval")
    ordered = list(steps(folder, case))
    same([r["name"] for r in records], [n for n, *_ in ordered], "supervisor order")
    previous = lo
    for (name, cwd, env, argv), row in zip(ordered, records, strict=True):
        out, err = streams(folder, name)
        a, b = row["startNs"], row["endNs"]
        need(type(a) is type(b) is int and previous <= a < b <= hi, "stage clock " + name)
        same(row, dict(name=name, cwd=str(cwd), env=env, argv=argv, startNs=a, endNs=b, exit=0,
                       stdout=digest(out), stderr=digest(err)), "supervisor step " + name)
        need(out.stat().st_nlink == err.stat().st_nlink == 1 and err.stat().st_size == 0,
             "aliased streams or diagnostics at " + name)
        previous = b
    return dict(schema=SCHEMA, review=review, command=key(job), sdk=sdk_pin,
                target=ORDER[case][-1], startNs=lo, endNs=hi, exit=0, steps=records,
                artifacts={n: w.snapshot(folder / n) for n in ("bundles", "project", "build")})


def inventory(folder, case):
    same(sorted(p.name for p in c.canonical(folder).iterdir()),
         sorted("setup bundles project build stdout stderr occurrences.json occurrences.stderr receipt.json".split()),
         "package stage outputs")
    same([p.name for p in c.canonical(folder / "project").iterdir()], ["packages"], "project root")
    same(sorted(p.name for p in c.canonical(folder / "bundles").iterdir()), sorted(ORDER[case]), "created set")
    c.exact(folder / "setup", [f"{action}-{n}/{stream}" for action in ("create", "install")
                               for n in ORDER[case] for stream in ("stdout", "stderr")])


def include_orders(plans):
    """The installer order and the include order of each translated unit are separate facts."""
    if plans[-1]["name"] != "Both":
        return {}
    table = {}
    for p in plans[-1]["translations"]:
        need(p["decl"] not in table, "duplicate combined declaration")
        table[p["decl"]] = p
    base = "examples/deterministic/"
    order = {}
    for sequence in ("AB", "BA"):
        library = table["Pair." + sequence.lower()]
        program = "Pair.client" + sequence
        client = table[program]
        headers = client["headers"]
        same([library["client"], client["client"], library["headers"], headers[0]],
             ["", base + "combined.cpp", headers, base + sequence.lower() + "/both.hpp"],
             "combined translation " + sequence)
        keys = {base + "accumulation.hpp": "A", base + "b/owner.hpp": "B"}
        order[program] = [keys[h] for h in headers if h in keys]
        same(order[program], list(sequence), "combined entry order " + sequence)
    same(sorted(table), sorted(["Pair.ab", "Pair.ba", *order]), "combined declarations")
    return order


def judgments(plans, case, obs):
    """Interpret the same checked declaration sites in both installation methods."""
    target = ORDER[case][-1]
    for plan in plans:
        for name in plan["roots"] + plan["controls"]:
            module, index, role = obs["claims"][name]
            need(type(index) is int and index >= 0, "theorem occurrence " + name)
            if name.startswith("InvokeCases.CombinedAB."):
                selector = name.rsplit(".", 1)[1] in ("caller", "witness")
                want = ["tests.framework.invoke.Combined", "selector"] if selector else [
                    "tests.framework.invoke.InstallCombined", "link"]
            else:
                want = [RESULTS[plan["name"]][0], "result"]
            same([module, role], want, "theorem role " + name)
    orders = include_orders(plans)
    if target == "Both":
        same(orders[NORMAL[case][0][1]], ORDER[case][:-1], "selected client order")
    normal = {}
    for theorem, program, value in NORMAL[case]:
        need(theorem in plans[-1]["roots"], "missing requested result " + theorem)
        normal[theorem] = dict(program=program, normal=value)
    return orders, normal


def shape(plans):
    """Use the same ownership rules for the source-package and plain Lake checks."""
    owners, claims = {}, []
    for p in plans:
        claims.extend(p["roots"] + p["controls"])
        for mod in c.module_list(p):
            need(mod not in owners, "duplicate application")
            owners[mod] = p["name"]
    charge = {}
    for role, name, *_ in c.schedule(plans, False):
        mod = name.partition("-")[2] if role in ("write", "check") else name
        need(name not in charge, "duplicate child")
        charge[name] = "shared" if role in ("tool", "scope", "replay") else owners[mod]
    replay = ["PackageAudit", *owners, *c.TOOLS]
    same([len(claims), len(replay), len(charge)], w.SIZES[plans[-1]["name"]], "scope sizes")
    return dict(jobs=list(charge), replay=replay, claims=claims, charge=charge)


def prices(profile, report, elapsed):
    """One owner per child. Replay, scope and audit helpers are shared."""
    charges, roles = Counter(), Counter()
    same(list(report["invocations"]), profile["jobs"], "child order")
    for name, row in report["invocations"].items():
        cost = row["endMs"] - row["startMs"]
        charges[profile["charge"][name]] += cost
        roles[row["role"]] += cost
    same(sum(charges.values()), elapsed, "child allocation")
    same(dict(roles), report["totalChildMs"], "role allocation")
    return dict(charges)


def results(folder, src, case, verify, observation):
    target = ORDER[case][-1]
    project, build = folder / "project", folder / "build"
    bundles = c.expectations(target)
    for n, bundle in bundles.items():
        for path, pin in bundle["files"] + bundle["pins"]:
            same(src["files"][path]["sha256"], pin, "reviewed input " + path)
        module, pin = RESULTS[n]
        same(dict(bundle["files"])[f"tests/framework/clients/{module}.lean"], pin, "reviewed results " + n)
        same(w.snapshot(folder / "bundles" / n), w.snapshot(project / "packages" / n),
             "created and installed package " + n)
        for action in ("create", "install"):
            out, _ = streams(folder, action + "-" + n)
            verb = "created" if action == "create" else "installed"
            text = f"{verb} {n} v1 ({len(bundle['files'])} sources)\n"
            need(out.read_bytes() == text.encode(), "setup acknowledgment " + action + "-" + n)

    plans, files, imports = c.installed(project, target, bundles)
    audit, occ = sdk.readers(folder.parent / sdk.SOURCE)
    report = audit.check_output(build, c.default_prefix(), plans, files, imports, bundles, False)
    claims = [n for p in plans for n in p["roots"] + p["controls"]]
    same(c.read(build / "verified.json"), claims, "completed claims")
    count, replay, size = w.SIZES[target]
    same(report["coverage"], dict(compiled=replay, replayAcknowledgements=replay, individuallyFresh=False,
                                  newBodyCredits=0, measuredClaims=count), "full verifier coverage")
    profile = shape(plans)
    jobs = profile["jobs"]
    same(report["replay"], profile["replay"], "named replay")
    same([len(claims), len(set(claims)), len(jobs)], [count, count, size], "recipe sizes")
    total = w.nested(build / "logs", "verify-" + target, jobs, verify["startNs"], verify["endNs"])
    owners = prices(profile, report, total)
    lines = []
    for name, rec in report["invocations"].items():
        lines.append(f"{name} 0 ({rec['endMs'] - rec['startMs']} ms)\n")
    lines.append(f"verified {target}, {count} claims\n")
    need((folder / "stdout").read_bytes() == "".join(lines).encode(), "verify stream")

    raw = coverage.read(folder / "occurrences.json", observation["stdout"])
    obs = occ.verify(raw, occ.reference(target, build))
    same([obs["schema"], obs["target"], obs["output"], obs["moduleAcknowledgements"], obs["ordinaryCredits"]],
         ["theseus.package.occurrence-audit/1", target, str(build), replay, 0], "occurrence coverage")
    same([m["module"] for m in obs["modules"]], report["replay"], "occurrence module order")
    same(sorted(obs["claims"]), sorted(claims), "theorem occurrences")
    orders, normal = judgments(plans, case, obs)
    return dict(target=target, installationOrder=ORDER[case], includeOrders=orders,
                normal=normal, claims=obs["claims"],
                children=size, childMs=total, ownerMs=owners, roleMs=report["totalChildMs"],
                moduleAcknowledgements=replay, duplicateChecks=obs["duplicateChecks"],
                individuallyFresh=False, ordinaryCredits=0)


def check_source(root, src, slot, job, review_pin, before):
    """Check one approved job against the workflow's authenticated predecessor row."""
    same(job, bind(root, src, slot), "reviewed package job")
    folder = root / job["output"]
    case = slot["case"]
    path = folder / "receipt.json"
    receipt = coverage.read(path, before["sha256"])
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)),
         "package predecessor")
    need(path.stat().st_nlink == 1, "aliased package receipt")
    inventory(folder, case)
    pin = sdk.check_sdk(root, sdk.SOURCE)
    same(receipt, supervisor(folder, case, job, review_pin, lo, hi, receipt["steps"], pin),
         "package receipt")
    stages = {r["name"]: r for r in receipt["steps"]}
    result = results(folder, src, case, stages["verify"], stages["occurrences"])
    same(digest(path), before["sha256"], "receipt during inspection")
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                revision=src["commit"], review=review_pin, command=key(job), observation=before["sha256"],
                case=case, key=job["keys"][0], elapsedNs={n: r["endNs"] - r["startNs"] for n, r in stages.items()},
                **result)
