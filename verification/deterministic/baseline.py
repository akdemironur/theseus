"""Read-only B0 inventory and A3 acceptance. Use Python in isolated mode."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "continuation"))
from predecessor import canonical, digest, key, read, require, same

# The archived driver bound absolute directories as well as the comparison
# policy. Never substitute a local machine's paths in a historical receipt.
ARCHIVE_SHA256 = "88cf18a2033071b302fb1ed7ed6e7380a9fdf7555c1c52a8c9ccba56f910e064"
LOCATION_KEYS = {"infrastructure", "original", "reader", "successor", "path"}


def load_policy(record=None):
    public = read(HERE / "baseline-policy.json")
    require(not LOCATION_KEYS.intersection(public), "machine paths in public policy")
    if record is None:
        return public
    require(record.is_file() and not record.is_symlink(), "missing archived launch record")
    data = record.read_bytes()
    same(sha256(data).hexdigest(), ARCHIVE_SHA256, "archived launch digest")
    archived = json.loads(data)
    same({k: v for k, v in archived.items() if k not in LOCATION_KEYS},
         public, "archived comparison policy")
    return archived


POLICY = load_policy()
DRIVER = "scripts/framework_accept.py"
RUNNER = "verification/continuation/runner.py"


def env():
    home = os.environ["HOME"]
    path = POLICY.get("path", f"{home}/.elan/bin:{home}/.cargo/bin:/usr/local/bin:/usr/bin:/bin")
    return dict(HOME=home, PATH=path, GIT_NO_REPLACE_OBJECTS="1",
                GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_OPTIONAL_LOCKS="0")


def git(src, *args):
    return subprocess.check_output(["git", *args], cwd=src, env=env(), text=True).strip()


def release(src):
    """Check the checkout before invoking any of its scripts."""
    same(git(src, "rev-parse", "HEAD", "HEAD^{tree}").splitlines(),
         [POLICY["launch"], POLICY["tree"]], "launch tree")
    require(not git(src, "status", "--porcelain", "--untracked-files=all"), "dirty launch")
    files = git(src, "ls-tree", "-r", "--name-only", "HEAD").splitlines()
    before = set(git(src, "ls-tree", "-r", "--name-only", POLICY["verification"]).splitlines())
    changes = git(src, "diff", "--name-status", "--no-renames",
                  POLICY["verification"], "HEAD").splitlines()
    require(len(before) == 2660 and len(changes) == 34 and
            all(s.startswith(("A\tverification/continuation/", "A\tverification/recovery/"))
                for s in changes), "changed verification inputs")
    # The old driver imports the interpreter, registered transfer readers and
    # archived fixtures by name. Reject unexpected scripts even in ignored paths.
    for dirname in ("scripts", "fuzz", "verification/continuation", "verification/recovery"):
        present = sorted(str(p.relative_to(src)) for p in (src / dirname).glob("*.py"))
        same(present, sorted(f for f in files if Path(f).parent == Path(dirname)
                             and f.endswith(".py")), f"{dirname} reader inventory")
    hashes = {f: digest(canonical(src / f)) for f in files}
    same(key(hashes), POLICY["inputs_sha256"], "release source closure")
    same(git(src, "log", "-1", "--format=%H", "--", "verification/continuation/*.py"),
         POLICY["continuation"], "continuation revision")
    with TemporaryDirectory() as cache:
        plan = subprocess.check_output(["python3", "-B", DRIVER, "plan"], cwd=src,
                                       env=dict(env(), PYTHONPYCACHEPREFIX=cache))
    same(sha256(plan).hexdigest(), POLICY["plan_sha256"], "B0 driver plan")
    return json.loads(plan), hashes


def pinned(path, field):
    same(digest(path), POLICY[field + "_sha256"], field)
    return read(path)


def gates(plan, successor=False):
    stages = plan["stages"]
    require(len(stages) == len(set(stages)) == 66 and not plan["pending"], "B0 stage set")
    # Serial acceptance conservatively chains every stage. The original
    # continuation has pool barriers that are independent of manifest order.
    result = []
    for i, stage in enumerate(stages):
        deps = stages[i-1:i] if i else []
        limit = "serial"
        if stage == "central-replay":
            limit = "central"
        elif stage.startswith("measurement-") or stage == "stress":
            limit = "paired"
        elif stage in ("aggregate", "fresh-aggregate"):
            limit = "aggregate"
        if successor and i >= 32:
            if stage.startswith("proof-") and stage != "proof-report":
                deps, limit = ["stress"], "campaign"
            elif stage == "proof-report":
                deps = ["proof-" + seed for seed in plan["launch"]]
            elif stage == "frozen":
                # The leaves share a pool with the three launch seeds.
                # Their report is registered after proof-report.
                deps, limit = ["stress"], "campaign"
            elif stage == "fresh":
                deps, limit = ["frozen", "proof-report"], "campaign"
            elif "replay-" in stage:
                limit = "cases"
            elif stage in ("aggregate", "fresh-aggregate"):
                prefix = "fresh-" if stage.startswith("fresh-") else ""
                deps = [s for s in stages[:i] if s.startswith(prefix + "replay-")]
            elif stage.startswith("extension-"):
                deps, limit = ["fresh-aggregate"], "extensions"
            elif stage == "tables":
                deps = stages[32:i]
        require(set(deps) <= set(stages[:i]), "forward dependency")
        result.append(dict(order=i, stage=stage, requires=deps, resource=limit,
                           owner="successor" if successor and i >= 32 else "serial"))
    return result


def historical(plan):
    """Compare release provenance. This cannot supply an acceptance verdict."""
    root = canonical(POLICY["original"])
    dest = canonical(POLICY["successor"])
    state = pinned(root / "ledger.json", "ledger")
    ctx = pinned(dest / "context.json", "context")
    summary = pinned(dest / ("summary-" + POLICY["head"] + ".json"), "summary")
    same([state["revision"], state["launch"], state["checkout"], state["plan"]],
         [POLICY["verification"], POLICY["canonical"], str(root), plan], "historical plan")
    same([ctx["output"], ctx["infrastructure"]["revision"], ctx["infrastructure"]["root"],
          ctx["compatibility"]["original"]["reader"], ctx["compatibility"]["original"]["ledger"]],
         [str(dest), POLICY["continuation"], str((Path(POLICY["infrastructure"]) / RUNNER).parent),
          POLICY["reader"], POLICY["ledger_sha256"]], "published paths")
    same([summary["context"], summary["journal"], summary["coverage"], summary["complete"],
          summary["inherited"], summary["successor"], summary["attempts"]["ok"]],
         [key(ctx), POLICY["head"], plan["stages"], True, 32, 34, 775], "successor report")
    same(sorted(summary["stages"]), sorted(plan["stages"][32:]), "remaining stages")
    return state, ctx, summary


def accepted_prefix(state, expected, complete):
    completed = []
    for i, attempt in enumerate(state["attempts"]):
        require(len(completed) < len(expected), "extra attempted stage")
        name = expected[len(completed)]
        same([attempt["stage"], attempt["path"]], [name, f"{i:03}-{name}"], "stage order")
        if attempt["status"] == "failed":
            require("error" in attempt and "seal" in attempt, "missing failure evidence")
            continue
        require(attempt["status"] == "ok" and attempt["commands"] and
                all(type(c["code"]) is int and not c["code"] for c in attempt["commands"]),
                "failed or unresolved command")
        completed.append(name)
    same(state["finished"], completed == expected, "completion flag")
    if complete:
        same(completed, expected, "missing stages")
    return completed


def descriptor(state, hashes, plan, root, revision):
    same([state["plan"], state["pending"], state["revision"], state["checkout"], state["launch"]],
         [plan, [], revision, str(root), POLICY["canonical"]], "execution context")
    same(state["pins"], {p: hashes[p] for p in POLICY["pins"]}, "dependency pins")
    same(state["sources"][0]["sha256"], POLICY["sources"][revision], "clean export")
    require(len(state["builds"]) == len(state["sources"]) == 4, "build inventory")
    scope = POLICY["preservation"]
    same([s["sha256"] for s in state["sources"][1:]], scope["exported_sources"], "historical exports")
    return dict(version=1, policy=key(POLICY), arm="preservation", revision=revision, source=state["sources"],
                dependencies=state["pins"], builds=state["builds"], plan=key(plan),
                environment=state["machine"], recipe=hashes[DRIVER], run=str(root))


def execution(context, gate, path, commands, result, seal):
    trial = dict(context=key(context), gate=gate, output=path, recipe=key(commands))
    return dict(**gate, id=key(trial), path=path, commands=trial["recipe"],
                evidence=seal, outcomes=key(result))


def unique(rows):
    for field in ("stage", "path", "id"):
        require(len({r[field] for r in rows}) == len(rows), f"duplicate {field} credit")


def inventory(state, context, plan, successor=None):
    layout = gates(plan, successor is not None)
    completed = accepted_prefix(state, plan["stages"], successor is None)
    if successor:
        same(completed, plan["stages"][:32], "serial checkpoint")
    rows, failures = [], []
    for item in state["attempts"]:
        path = str(Path(context["run"]) / item["path"])
        if item["status"] == "failed":
            failures.append(dict(path=path, reason=item["error"], attempt=key(item)))
            continue
        row = execution(context, layout[len(rows)], path, item["commands"], item["result"], item["seal"])
        row.update(command_count=len(item["commands"]),
                   wall_s=sum(c["wall_s"] for c in item["commands"]))
        rows.append(row)
    if successor:
        ctx, report = successor
        for gate in layout[len(rows):]:
            label = gate["stage"]
            item = report["stages"][label]
            job = canonical(item["output"])
            require(job.is_relative_to(Path(ctx["output"]) / "jobs"), "foreign stage output")
            rows.append(execution(dict(context, continuation=key(ctx)), gate, str(job),
                                  item["certificate"], item["result"], item["certificate"]))
    unique(rows)
    same([r["stage"] for r in rows], plan["stages"], "missing stages")
    return dict(context=context, gates=rows, failures=failures,
                continuation=successor[1]["attempts"] if successor else None)


def compare(expected, reported):
    """Recompute all derived fields. Only the new check's time may vary."""
    unique(reported["gates"])
    same(sorted(expected), sorted(reported), "receipt fields")
    for field in ("context", "gates", "failures", "continuation", "analysis"):
        same(reported[field], expected[field], field)
    old = reported["receipt"].copy()
    timing = old.pop("check_ns")
    require(type(timing) is int and timing > 0, "invalid check time")
    same(old, {k:v for k, v in expected["receipt"].items() if k != "check_ns"},
         "check invocation")


def readback(src, root, plan, hashes, history, audit, against):
    if history:
        same(str(src), POLICY["infrastructure"], "infrastructure checkout")
        state, ctx, rep = historical(plan)
        cmd = ["python3", "-I", "-B", RUNNER, "check", str(root),
               POLICY["successor"], "--reader", POLICY["reader"]]
        revision, successor = POLICY["verification"], (ctx, rep)
    else:
        state = read(root / "ledger.json")
        revision, successor = POLICY["launch"], None
        cmd = ["python3", "-B", DRIVER, "check", str(root)]
    context = descriptor(state, hashes, plan, root, revision)
    ledger = digest(root / "ledger.json")
    data = inventory(state, context, plan, successor)
    audit.mkdir()
    with (audit / "check.log").open("xb") as output:
        started = monotonic_ns()
        result = subprocess.run(cmd, env=env(), cwd=src, stdout=output, stderr=subprocess.STDOUT)
    receipt = dict(command=cmd, cwd=str(src), environment=env(), ledger=ledger,
                   check_ns=monotonic_ns()-started, exit=result.returncode, log=digest(audit / "check.log"))
    save(audit / "attempt.json", receipt)
    result.check_returncode()
    same(digest(root / "ledger.json"), ledger, "ledger after independent check")
    if history:
        historical(plan)
    same(release(src), (plan, hashes), "launch after independent check")
    from reconcile import analyze
    analysis = analyze(src, data, plan, audit,
                       successor=POLICY["successor"] if history else None)
    same(digest(root / "ledger.json"), ledger, "ledger after reconciliation")
    verified = dict(data, receipt=receipt, analysis=analysis)
    if against:
        compare(verified, read(against / "verified.json"))
        for name in ("matched", "generated"):
            same(digest(against / (name + ".json")), analysis[name], name)
    save(audit / "verified.json", verified)
    print(f"Checked {len(data['gates'])} B0 gates, ledger {ledger}, no new trials")


def save(path, obj):
    with path.open("x") as f:
        json.dump(obj, f, indent=2, sort_keys=True, allow_nan=False)
        f.write("\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "historical", "run", "resume", "check"))
    parser.add_argument("--source", type=canonical, required=True)
    parser.add_argument("--out", type=canonical)
    parser.add_argument("--audit", type=canonical)
    parser.add_argument("--against", type=canonical, help="earlier audit to independently cross-check")
    parser.add_argument("--packages", type=canonical)
    parser.add_argument("--launch-record", type=canonical,
                        help="original machine record, required only for historical verification")
    args = parser.parse_args()
    if args.action == "historical" and args.launch_record is None:
        parser.error("historical verification requires the original --launch-record")
    if args.launch_record is not None:
        if args.action != "historical":
            parser.error("--launch-record applies only to historical verification")
        POLICY.update(load_policy(args.launch_record))
    require(not args.against or args.action in ("check", "historical"), "comparison needs a check")
    for policy in ("panel/direct-v1.json", "matrix/plan.json"):
        same(digest(HERE / policy), POLICY["preservation"][policy], policy)
    src = args.source
    plan, hashes = release(src)
    if args.action == "plan":
        print(json.dumps(dict(policy=POLICY, inventory=plan, historical=gates(plan, True),
                              recovery=gates(plan)), indent=2))
        return
    history = args.action == "historical"
    require(history == (args.out is None), "supply --out for serial runs only")
    root = canonical(POLICY["original"]) if history else args.out
    if args.action in ("check", "historical"):
        protected = [src, root]
        if history:
            protected.extend((Path(POLICY["reader"]), Path(POLICY["successor"])))
        require(args.audit is not None and not any(args.audit.is_relative_to(p)
                                                   for p in protected), "external --audit needed")
        return readback(src, root, plan, hashes, history, args.audit, args.against)
    require(not args.audit and not root.is_relative_to(src), "use new external output")
    require(not root.is_relative_to(HERE.parent.parent), "use output outside the checkout")
    cmd = ["python3", "-B", DRIVER, args.action, str(root)]
    if args.action == "resume":
        require(not args.packages, "cannot change packages on resume")
        descriptor(read(root / "ledger.json"), hashes, plan, root, POLICY["launch"])
    elif args.packages:
        cmd.extend(["--packages", str(args.packages)])
    os.chdir(src)
    os.execvpe(cmd[0], cmd, env())


if __name__ == "__main__":
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -I -B")
    sys.path.insert(0, str(HERE))
    main()
