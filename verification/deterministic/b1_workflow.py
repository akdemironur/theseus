"""Bind the B1 workflow reservation and check its retained observations. No launcher."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys

BASE = Path("verification/deterministic")
SELF = BASE / "b1_workflow.py"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as coverage
import b1_registry as registry
import b1_current_build as current
import b1_packages as packages
import b1_plain as plain
import b1_consumers as consumers
from development import workflow
from b1_coverage import need, key
from development.workflow import digest, same

ARMS = ["transport-edit", "clean-reconstruction"]
SCHEMA = "theseus.b1-workflow/1"
OUTPUT = "workflow"


def bind(root, src, reservation, fresh):
    """Only this locally reconstructed command may own both workflow keys."""
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(workflow.ROOT)
         and not any(c in str(root) for c in ":\n\r\\"), "external job root")
    parent = root / OUTPUT
    need(not fresh or not os.path.lexists(parent), "reused workflow directory")
    for module in [SELF, workflow.SELF, Path(registry.SELF), Path(current.SELF),
                   packages.SELF, packages.sdk.SELF, consumers.SELF, plain.SELF, plain.GEN]:
        same(src["files"][str(module)]["sha256"], digest(workflow.ROOT / module),
             "gate source " + str(module))
    need(reservation["revision"] == src["commit"] and reservation["lane"] == "serial"
         and reservation["condition"] is None and len(reservation["keys"]) == 2, "workflow binding")
    return dict(**reservation, output=OUTPUT, env=workflow.environment(),
                argv=[sys.executable, "-IB", str(workflow.SELF), "run", str(parent / "trial")])


def propose(release, snapshot, scope, pin, root):
    spec = coverage.reservations(release, snapshot, scope, pin)
    src = coverage.read(snapshot, coverage.read(scope, pin)["snapshot"])["source"]
    job, = [j for j in spec["jobs"] if j["keys"] == spec["series"]["workflow"]]
    return bind(root, src, job, True)


def installation_jobs(root, source, slots, fresh=False):
    """Derive the exact build and installation commands, including every promoted slot."""
    build = current.bind(root, source, current.reservation(source), fresh)
    jobs = {current.KEY: build}
    for k, slot in slots.items():
        if slot["row"] != "packages":
            continue
        reader = plain if slot["arm"] == "plain-lake" else packages
        job = reader.bind(root, source, slot, fresh)
        same(job["keys"], [k], "installation slot")
        jobs[k] = job
    return jobs


def installations(release, snapshot, scope, pin, root):
    spec = coverage.reservations(release, snapshot, scope, pin)
    lock = coverage.read(scope, pin)
    source = coverage.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = coverage.policies()
    slots, _ = coverage.inventory(matrix, panel, lock["decisions"])
    jobs = installation_jobs(root, source, slots, True)
    same(list(jobs), [current.KEY, *spec["series"]["packages"]], "installation coverage")
    reservations = {r["keys"][0]: r for r in spec["jobs"]}
    for k, job in jobs.items():
        same({f:job[f] for f in reservations[k]}, reservations[k], "installation reservation")
    return jobs


def approved(release, snapshot, plan, review, pin, root):
    """Recheck the whole static review, then specialize the ordered two-key controller."""
    routes = dict(coverage.check(release, snapshot, plan, review, pin)["final"])
    lock = coverage.read(review, pin)
    source = coverage.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = coverage.policies()
    slots, _ = coverage.inventory(matrix, panel, lock["decisions"])
    keys = [k for k, s in slots.items() if s["row"] == "workflow"]
    same([slots[k]["arm"] for k in keys], ARMS, "ordered workflow arms")
    policy = key([dict(policy=key(slots[k]), lane=slots[k]["lane"], revision=source["commit"])
                  for k in keys])
    job = bind(root, source, dict(keys=keys, lane="serial", revision=source["commit"],
                                  condition=None, policy=policy), False)
    wave = routes[keys[0]]["wave"]
    for i, k in enumerate(keys):
        route = routes[k]
        same([route[f] for f in ("kind", "wave", "output", "ordinal", "command")],
             ["driver", wave, OUTPUT, i, key(job)], "workflow route")
    before = ["legacy/current-build", "registry", *(k for k, s in slots.items() if s["row"] == "packages")]
    need(all(routes[k]["wave"] < wave for k in before), "missing prerequisite barrier")
    # Bind the expected registry observation before opening any run logs.
    reviewed = coverage.read(plan, lock["plan"])
    stage, = [j for s in reviewed["stages"] for j in s["jobs"] if j["keys"] == ["registry"]]
    # Only the reviewed route can own a prerequisite, including commands outside the driver.
    commands = [j for wave in reviewed["stages"] for j in wave["jobs"]]
    commands += [extra["job"] for extra in lock["additional"]]
    owners = {k: j for j in commands for k in j["keys"] if k in before}
    same(sorted(owners), sorted(before), "prerequisite commands")
    for k in before:
        same([owners[k]["keys"], key(owners[k])], [[k], routes[k]["command"]], "prerequisite owner")
    return source, lock["snapshot"], job, {k: routes[k] for k in before}, stage["argv"], owners, slots


def predecessor(root, before, receipt, snapshot_pin, registry_argv, source, owners, slots):
    """First check outer chronology and bindings, then reopen each supported prerequisite."""
    prior = receipt["before"]
    need(isinstance(prior, dict) and prior.keys() == before.keys(), "predecessor keys")
    seen = set()
    end = 0
    for name in sorted(before, key=lambda k: before[k]["wave"]):
        route, row = before[name], prior[name]
        lo, hi = row["startNs"], row["endNs"]
        need(type(lo) is type(hi) is int and 0 < lo and end <= lo < hi <= receipt["startNs"],
             "predecessor interval " + name)
        end = hi
        path = root / route["output"] / "receipt.json"
        same(row, dict(command=route["command"], startNs=lo, endNs=hi, exit=0,
                       sha256=digest(path)), "predecessor " + name)
        need(row["sha256"] not in seen, "repeated predecessor receipt")
        seen.add(row["sha256"])
    folder = root / before["registry"]["output"]
    pin = prior["registry"]["sha256"]
    reg = coverage.read(folder / "receipt.json", pin)
    same(registry_argv, [sys.executable, "-IB", registry.SELF, "run", str(folder), reg["review"],
                         "--plan-sha256", snapshot_pin, "--expected-sha256", reg["expectedSha256"]],
         "reviewed registry command")
    # Passing a non-null, checked pin is mandatory. Never invoke the registry producer.
    same(registry.stage(folder, Path(reg["review"]), snapshot_pin, reg["expectedSha256"], pin),
         pin, "registry verification")
    need(prior["registry"]["startNs"] <= reg["start"] < reg["end"] <= prior["registry"]["endNs"],
         "registry interval")
    review = receipt["review"]
    build = current.check(root, source, owners[current.KEY], review, prior[current.KEY], reg)
    same([build["build"], build["planSha256"]], [reg["context"]["build"], snapshot_pin],
         "current build and registry")
    details = {current.KEY: build, "registry": dict(observation=pin)}
    pairs = {}
    for k in before:
        if k in (current.KEY, "registry"):
            continue
        slot = slots[k]
        if slot["arm"] == "source-package":
            details[k] = packages.check_source(root, source, slot, owners[k], review, prior[k])
        else:
            same(slot["arm"], "plain-lake", "package comparison")
            details[k] = plain.check_plain(root, source, slot, owners[k], review, prior[k])
        pair = tuple(slot[f] for f in ("case", "protocol", "trial", "output"))
        reading = details[k]
        same([reading["key"], reading["case"]], [k, slot["case"]], "package key")
        peers = pairs.setdefault(pair, {})
        need(slot["arm"] not in peers, "duplicate comparison arm")
        peers[slot["arm"]] = [reading[f] for f in ("target", "installationOrder", "includeOrders",
            "normal", "claims", "children", "moduleAcknowledgements", "individuallyFresh", "ordinaryCredits")]
    for pair, peers in pairs.items():
        same(sorted(peers), ["plain-lake", "source-package"], "comparison coverage")
        same(peers["plain-lake"], peers["source-package"], "comparison observations " + str(pair))
    # Detect replacement between independent readers and before inspecting the workflow.
    for k, item in details.items():
        same([item["observation"], digest(root / before[k]["output"] / "receipt.json")],
             [prior[k]["sha256"]] * 2, "changed prerequisite " + k)
    return build["build"], details


def result(root, source, job, pin, receipt, build):
    """Bind raw outer streams and stage clocks to a fresh reconstruction of all seven readers."""
    folder = root / OUTPUT
    out = folder / "trial"
    same(sorted(p.name for p in folder.iterdir()), ["receipt.json", "stderr", "stdout", "trial"],
         "outer inventory")
    workflow.c.canonical(out)
    start, end = receipt["startNs"], receipt["endNs"]
    need(type(start) is type(end) is int and 0 < start < end, "workflow interval")
    same(receipt, dict(schema=SCHEMA, review=pin, command=key(job), cwd=str(workflow.ROOT),
                       before=receipt["before"], startNs=start, endNs=end, exit=0,
                       stdout=digest(folder / "stdout"), stderr=digest(folder / "stderr"),
                       manifest=digest(out / "manifest.json"), index=digest(out / "index.json")),
         "outer receipt")
    plan = workflow.context(out)
    same([plan["revision"], plan["tree"], plan["environment"], plan["directory"], plan["cwd"]],
         [source["commit"], source["tree"], job["env"], str(out), str(workflow.ROOT)], "controller context")
    for f, value in plan["inputs"].items():
        same(value, source["files"][f]["sha256"], "workflow source " + f)
    for tool, value in build["tools"].items():
        # The registry canonicalizes Python while the package gate retains the invocation path.
        name = sys.executable if tool == str(Path(sys.executable).resolve()) else tool
        same(plan["tools"][name], value, "build tool " + tool)
    same(workflow.read(out / "manifest.json"), plan, "controller manifest")
    # All reader commands come from local source. Never execute a submitted command or producer.
    verdict = workflow.verify(out, plan, complete=True)
    same(workflow.context(out), plan, "controller during check")
    same([verdict["scope"], verdict["acceptance"], verdict["newBodyCredits"]],
         ["public-development", False, 0], "unsupported credit")
    same(workflow.read(out / "index.json"), verdict, "controller index")
    names = [s["name"] for s in plan["steps"]]
    same([r["name"] for r in verdict["stages"]], names, "stage order")
    need((folder / "stdout").read_bytes() == (json.dumps(verdict, sort_keys=True, indent=2) + "\n").encode()
         and (folder / "stderr").read_bytes() == "".join("Starting " + n + "\n" for n in names).encode(),
         "workflow streams")
    previous = start
    for stage in verdict["stages"]:
        raw = workflow.read(out / "log" / stage["name"] / "result.json")
        same(workflow.key(raw), stage["receipt"], "child pin")
        lo, hi = raw["startNs"], raw["endNs"]
        need(type(lo) is type(hi) is int and previous <= lo < hi <= end, "child outside controller")
        same(stage["wallNs"], hi - lo, "child duration")
        previous = raw["endNs"]
    split = names.index("rebuild")
    same(names[split-1:split+2], ["graph-Edit-replay", "rebuild", "bad"], "rebuild boundary")
    # Assign each stage once. The cross-check compares both arms and is shared.
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                revision=source["commit"], review=pin, command=key(job),
                arms=[dict(key=k, arm=a, stages=rows) for k, a, rows in zip(
                    job["keys"], ARMS, [names[:split], ["rebuild"]], strict=True)],
                shared=names[split+1:], comparison=verdict["comparison"])


def check(release, snapshot, plan, review, pin, root, observation):
    src, snapshot_pin, job, before, registry_argv, owners, slots = approved(
        release, snapshot, plan, review, pin, root)
    path = root / OUTPUT / "receipt.json"
    receipt = coverage.read(path, observation)
    same(receipt["review"], pin, "receipt review")
    # Preserve the existing verifier's exclusive trial lock during inspection.
    trial = root / OUTPUT / "trial"
    fd = os.open(trial, os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        build, prior = predecessor(root, before, receipt, snapshot_pin, registry_argv, src, owners, slots)
        data = result(root, src, job, pin, receipt, build)
        same(digest(path), observation, "receipt during check")
        return dict(data, observation=observation, prerequisites=prior)
    finally:
        os.close(fd)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == workflow.ROOT,
         "use python3 -IB at the project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    sub = parser.add_subparsers(dest="action", required=True)
    for name, args in (("job", "release snapshot scope root"), ("installations", "release snapshot scope root"),
                       ("check", "release snapshot plan review root")):
        p = sub.add_parser(name, allow_abbrev=False)
        for arg in args.split():
            p.add_argument(arg, type=Path)
        p.add_argument("--pin", required=True)
        if name == "check":
            p.add_argument("--observation", required=True)
    options = vars(parser.parse_args())
    action = options.pop("action")
    data = {"check": check, "job": propose, "installations": installations}[action](**options)
    sys.stdout.buffer.write(coverage.encode(data) + b"\n")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"workflow rejected: {exc}")
