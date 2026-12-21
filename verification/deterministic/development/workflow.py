"""One local package trial. Check only reads data and repeats the Python readers."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
BASE = Path("verification/deterministic")
EDIT = BASE / "edit-package"
AUDIT = BASE / "package-audit"
SELF = BASE / "development/workflow.py"
SOURCE = "scripts/SourcePackage.lean"
CONTROLS = "tests/framework/packages/Controls.lean"
sys.path.insert(0, str(ROOT / AUDIT))
import check as c
import bad_supply
import projected
import relink
from check import digest, need, read, same

SCHEMA = "theseus.ordered-packages/1"
PROVIDERS = ["OwnerDestroy", "Reset", "Replace", "OwnerTransfer", "OwnerProvider"]
# Claims, replayed modules, inner commands including import writes and readbacks.
SIZES = {"A": (6, 26, 39), "B": (6, 24, 31), "Both": (24, 84, 111)}
COUNTS = {"verify-A": 39, "verify-B": 31, "verify-Both": 111, "initial": 11,
          "relink": 107, "final": 11, "rebuild": 111, "bad": 19}


def schedules():
    """Derive the nested sequence from the recipes and reader rules, never from trial data."""
    groups = {n: [c.recipe(m) for m in c.GROUPS[n]] for n in SIZES}
    both = groups["Both"]
    jobs = {"verify-" + n: c.schedule(plans, False) for n, plans in groups.items()}
    jobs.update(initial=projected.jobs(Path("check-pair"), projected.INITIAL, []),
                relink=relink.ordered(both),
                final=projected.jobs(Path("edited/work"), projected.STAGES, [Path("edited/controls")]),
                rebuild=c.schedule(both, False), bad=bad_supply.jobs(both))
    names = {n: [job[1] for job in schedule] for n, schedule in jobs.items()}
    same({n: len(xs) for n, xs in names.items()}, COUNTS, "schedule sizes")
    need(all(len(set(xs)) == len(xs) for xs in names.values()), "duplicate child name")
    return names


def commands(w, roots):
    """All paths derive from the one newly created data tree, including prior and rebuild."""
    pair, prior, edit = w / "pair", w / "check-pair", w / "edited"
    tool, initial, final = w / "tool", w / "initial", w / "final"
    pkg = ["lake", "env", "lean", "-j1", "--run", SOURCE]
    lean = ["lake", "env", "lean", "-j1", "-R"]
    project = ["bash", EDIT / "project.sh"]
    result = []

    def add(name, argv, *owns, **env):
        result.append(dict(name=name, argv=list(map(str, argv)), outputs=list(owns),
                           env={k: str(v) for k, v in env.items()}))

    def reader(name, module, *args):
        add(name, [sys.executable, "-IB", AUDIT / (module + ".py"), *args])

    def dependency(variant, consumer, build):
        # Same dependencies as the bridge, plus a private location for each audit object.
        src = "tests/framework/edited"
        paths = [consumer / "objects", build / "proofs", build / "native", *roots]
        names = ["ProjectedDependency", "ProjectedDependency" + variant]
        for label, unit in zip(("core", "site"), names):
            dest = "graph/" + variant + "/" + label
            paths.insert(0, w / dest)
            add(f"graph-{variant}-{label}", ["lean", "-j1", "-DElab.async=false", "-R", src,
                "-o", w / dest / (unit + ".olean"), f"{src}/{unit}.lean"], dest,
                LEAN_PATH=os.pathsep.join(map(str, paths)))
        add(f"graph-{variant}-replay", ["leanchecker", "-v", *names],
            LEAN_PATH=os.pathsep.join(map(str, paths)))

    for n in SIZES:
        add("create-" + n, [*pkg, "create", BASE / "packages" / (n + ".json"), w / n], n)
    for n in ("A", "B"):
        out = "only-" + n
        add("install-" + n, [*pkg, "install", w / n, w / out], out)
        add("verify-" + n, [*pkg, "verify", w / out, n, w / ("check-" + n)], "check-" + n)
    for n in SIZES:
        add("pair-" + n, [*pkg, "install", w / n, pair], "pair/packages/" + n)
    add("inspect", [*pkg, "inspect", pair, "Both"])
    add("verify-Both", [*pkg, "verify", pair, "Both", prior], "check-pair")
    add("tool", [*lean, "scripts", "-o", tool / "SourcePackage.olean", SOURCE], "tool")
    add("install-tests", [*lean, ".", CONTROLS], "controls",
        LEAN_PATH=tool, PACKAGE_CONTROLS=w / "controls")
    add("initial", [*project, tool, pair, prior, initial], "initial")
    dependency("Original", initial, prior)
    for mode, outputs in (("prepare", "source tool A Both installed"), ("relink", "work"),
                          ("controls", "original incompatible controls")):
        add(mode, ["bash", EDIT / "workflow.sh", mode, pair, prior, edit],
            *("edited/" + s for s in outputs.split()))
    add("final", [*project, edit / "tool", edit, final], "final")
    dependency("Edit", final, edit / "work")
    add("rebuild", [*pkg, "verify", edit / "installed", "Both", w / "rebuilt"], "rebuilt")
    add("bad", ["bash", EDIT / "bad.sh", edit / "tool", edit, w / "bad"], "bad")
    for n in ("A", "B"):
        reader("read-" + n, "check", "verify", n, w / ("only-" + n), w / ("check-" + n))
    reader("read-Both", "check", "verify", "Both", pair, prior)
    reader("read-relink", "relink", pair, prior, edit / "installed", edit / "work",
           "--portable", edit / "source", "--rebuilt", w / "rebuilt")
    for name in ("projected", "test_projected"):
        reader("read-" + name, name, pair, prior, edit, final, "--initial", initial, "--ordered")
    reader("read-bad", "bad_supply", edit, w / "bad/rejected")
    return result


def environment():
    prefix = c.canonical(c.default_prefix())
    return dict(PATH=f"{prefix}/bin:/usr/bin:/bin", HOME=str(Path.home()), LANG="C.UTF-8",
                LC_ALL="C.UTF-8", TZ="UTC", CXX="g++", CLANGXX="clang++-22", LEAN_NUM_THREADS="1",
                ELAN_HOME=str(prefix.parent.parent))


def context(out):
    need(Path.cwd() == ROOT == c.ROOT and Path(__file__).absolute() == ROOT / SELF,
         "run the committed gate at the root")
    env = environment()
    prefix = c.default_prefix()

    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args],
                                       env=dict(env, GIT_NO_REPLACE_OBJECTS="1"), text=True).strip()

    need(not git("status", "--porcelain", "--untracked-files=all"), "uncommitted checkout")
    head, tree = git("rev-parse", "HEAD", "HEAD^{tree}").splitlines()
    sources = {str(SELF), SOURCE, CONTROLS, *c.PINS}
    plans = [c.recipe(n) for n in SIZES]
    c.declarations({s: ROOT / s for plan in plans for s in c.sources(plan)}, plans)
    for n in SIZES:
        sources.update(c.sources(c.recipe(n)))
        sources.add(str(BASE / "packages" / (n + ".json")))
    for folder, suffixes in [(EDIT, {".lean", ".patch", ".sh"}), (AUDIT, {".py"}),
                              (Path("tests/framework/edited"), {".lean"}),
                              (Path("tests/framework/derived"), {".lean"})]:
        sources.update(str(p) for p in folder.iterdir() if p.suffix in suffixes)
    same(git("ls-files", "--", *sorted(sources)).splitlines(), sorted(sources), "tracked inputs")
    tools = [*(prefix / "bin" / m for m in ("lake", "lean", "leanchecker")),
             ROOT / ".lake/build/bin/theseus", Path(sys.executable),
             *(Path("/usr/bin") / m for m in ("g++", "clang++-22", "bash", "patch", "sha256sum"))]
    roots = c.search_roots(prefix)
    for root in roots:
        for variant in ("", "Original", "Edit"):
            need(not os.path.lexists(root / f"ProjectedDependency{variant}.olean"),
                 f"shadowed dependency audit under {root}")
    return dict(schema=SCHEMA, revision=head, tree=tree, cwd=str(ROOT), directory=str(out),
                inputs={p: digest(ROOT / p) for p in sorted(sources)}, environment=env,
                tools={str(p): digest(p.resolve()) for p in tools},
                steps=commands(out / "data", roots))


def key(obj):
    return hashlib.sha256(c.encoded(obj)).hexdigest()


def snapshot(path):
    entries = {}
    need(c.canonical(path).is_dir(), f"missing directory {path}")
    for p in path.rglob("*"):
        need(not p.is_symlink() and (p.is_dir() or (p.is_file() and p.stat().st_nlink == 1)),
             f"aliased or special output {p}")
        entries[str(p.relative_to(path))] = None if p.is_dir() else digest(p)
    need(entries, f"empty artifact {path}")
    return key(entries)


def output_pins(w, step):
    return {rel: snapshot(w / rel) for rel in step["outputs"]}


def write(path, record):
    with path.open("xb") as f:
        f.write(c.encoded(record) + b"\n")


def execute(out, plan):
    w = out / "data"
    w.mkdir()
    (out / "log").mkdir()
    write(out / "manifest.json", plan)
    for step in plan["steps"]:
        name = step["name"]
        folder = out / "log" / name
        folder.mkdir()
        need(not any(os.path.lexists(w / p) for p in step["outputs"]), "preexisting output " + name)
        if name == "tool":
            (w / "tool").mkdir()
        if name.startswith("graph-") and step["outputs"]:
            (w / step["outputs"][0]).mkdir(parents=True)
        print("Starting " + name, file=sys.stderr, flush=True)
        start = time.monotonic_ns()
        result = dict(command=step, startNs=start, exit=None, artifacts={})
        try:
            with (folder / "stdout").open("xb") as stdout, (folder / "stderr").open("xb") as stderr:
                result["exit"] = subprocess.run(step["argv"], cwd=ROOT, env=plan["environment"] | step["env"],
                                                stdout=stdout, stderr=stderr).returncode
            result["endNs"] = time.monotonic_ns()
            same(result["exit"], 0, "exit " + name)
            need(not (folder / "stderr").stat().st_size, "diagnostics " + name)
            result["artifacts"] = output_pins(w, step)
        except (OSError, ValueError) as exc:
            result.setdefault("endNs", time.monotonic_ns())
            result["error"] = str(exc)
            raise
        finally:
            for stream in ("stdout", "stderr"):
                if (folder / stream).is_file():
                    result[stream] = digest(folder / stream)
            write(folder / "result.json", result)


def layout(out, steps, complete):
    expected = {"manifest.json", "log", "data"} | ({"index.json"} if complete else set())
    same(sorted(p.name for p in out.iterdir()), sorted(expected), "run entries")
    c.exact(out / "log", [f"{s['name']}/{leaf}" for s in steps for leaf in ("stdout", "stderr", "result.json")])
    # Disjoint ownership of every output subtree, including intermediate bundles.
    children = {}
    for s in steps:
        for rel in s["outputs"]:
            p = Path(rel)
            while p.name:
                children.setdefault(p.parent, set()).add(p.name)
                p = p.parent
    for rel, names in children.items():
        same(sorted(p.name for p in c.canonical(out / "data" / rel).iterdir()), sorted(names), "layout " + str(rel))


def nested(logs, name, jobs, start, end):
    same(sorted(d.name for d in logs.iterdir()), sorted(jobs), "inner jobs " + name)
    previous, total = start // 1000000, 0
    for job in jobs:
        status = read(logs / job / "status.json")
        lo, hi, elapsed = status["startMs"], status["endMs"], status["elapsedMs"]
        need(type(lo) is type(hi) is type(elapsed) is int and previous <= lo <= hi <= end // 1000000,
             f"child order or interval {name}: {job}")
        same(elapsed, hi - lo, "inner elapsed " + job)
        same(status["exit"], int((name, job) == ("bad", "Accumulator")), "inner exit " + job)
        previous, total = hi, total + elapsed
    return total


def install_output(lines):
    path = "examples/deterministic/b/owner.hpp"
    reasons = ["missing dependency B", "conflicting declaration Accumulator", "conflicting package A",
               "incompatible version A", "missing source dependency " + path, "stale input " + path,
               "unexpected member src/B.olean", "incompatible verifier", "invalid source path",
               "invalid module group", "invalid package format"]
    installed = {n: f"installed {n} v1 ({len(c.sources(c.recipe(n)))} sources)" for n in SIZES}
    rejected = ["rejected " + x for x in reasons]
    same(lines, [installed["A"], installed["A"], *rejected[:3], installed["B"], *rejected[3:],
                 installed["Both"], "checked 12 installation controls"], "installation controls")


def dependency_output(w, step, text):
    _, variant, role = step["name"].split("-")
    core = "ProjectedDependency"
    if role == "replay":
        same(sorted(text.splitlines()), ["replaying " + core, "replaying " + core + variant],
             "dependency replay " + variant)
        return
    base = w / step["outputs"][0]
    unit = core if role == "core" else core + variant
    obj = unit + ".olean"
    c.exact(base, [obj])
    with c.regular(base / obj).open("rb") as stream:
        head = stream.read(16)
    need(head.startswith(b"olean") and head[7:].startswith(b"4.37.1\0"), "audit object " + unit)
    if role == "core":
        header, _, text = text.partition("\n")
        same(header, "projected AB verified 39 reachable declarations and 40 direct edges", "dependency graph")
        names = [core + ".linked", *("DerivedPair.Consumer." + n for n in ("caller", "installed", "safe"))]
    else:
        names = [core + "." + variant + ".source"]
    report = c.audit_text(unit, c.regular(step["argv"][-1]).read_text(), text, set())
    same(report["axioms"], [[n, ["propext", "Classical.choice", "Quot.sound"]] for n in names],
         "dependency roots " + unit)


def projection_controls():
    """Expected mutations and their distinguishing diagnostics, independent of reader output."""
    reasons = dict.fromkeys(["wrong-root", "hidden-public-provider", "missing-public-native",
                             "stage-order", "wrong-source-order"], "projected inputs")
    reasons.update({
        "incomplete": "completion marker", "missing-job": "job set",
        "stale-public/ClientAB.olean": "edited public object",
        "stale-src/ProjectedEdit.lean": "consumer source",
        "stale-objects/DerivedCombined.olean": "status DerivedCombined",
        "stale-result-path": "command ProjectedEdit", "parallel": "command DerivedCombined",
        "wrong-cwd": "command DerivedCombined", "stderr": "stderr DerivedCombined",
        "failed-command": "status DerivedCombined", "boolean-exit": "status DerivedCombined",
        "time": "status DerivedCombined", "overlap": "order DerivedCombined", "premature": "order DerivedShape",
        'DerivedCombined-"required"': "trace", 'DerivedCombined-{"declarations"': "duplicate field",
        "BridgeLink-Combined.Install.specAB": "trace", "BridgeControls-Owner.Native.Installed.ops": "trace",
        "BridgeResults-matched DerivedPair.Consumer.caller": "trace",
        "ProjectedEdit-'Edited.rejectOldPrefix'": "axiom report", "ProjectedEdit-propext": "unexpected axioms",
        "ProjectedOpen-propext, ": "axiom report", "hidden-indirect": "invisible or late",
        "wrong-initial-claim": "wrong axiom declaration ProjectedOriginal.moved",
        "different-prior": "prior build", "different-consumer": "changed caller",
        "wrong-origin": "B proof origins", "wrong-role": "opening role", "mixed-result": "audit across edit",
        "mixed-imports": "imports across edit", "mixed-closures": "closures across edit",
        "shared-view": "shared projection output", "stale-initial-AB": "changed public objects",
        "different-public": "changed public objects", "relink-too-soon": "before relink",
    })
    for name in ("ProjectedOpen", "check-open", "BridgeLink", "check-link"):
        reasons["visibility-" + name] = "command " + name
    for name in ("check-open", "check-link", "check-results"):
        for prefix in ("omission-", "repeat-"):
            reasons[prefix + name] = "replay acknowledgements"
    for name in ("DerivedCombined", "BridgeLink", "ProjectedOriginal"):
        reasons["early-controls-" + name] = "command " + name
    same(len(reasons), 53, "expected projection controls")
    return reasons


def crosscheck(w, reports):
    """Require the same claims, B origins, omitted work, reconstruction and controls."""
    for n, (claims, modules, jobs) in SIZES.items():
        report = reports[n]
        same([report["schema"], report["target"], report["action"], len(report["claims"]),
              len(report["replay"]), len(report["invocations"])],
             ["theseus-package-audit-1", n, "verify", claims, modules, jobs], "package coverage " + n)
    prior, link, pair = reports["Both"], reports["relink"], reports["projected"]
    same(link["originalInventory"], prior["inventory"], "same original verification")
    same(link["claims"], prior["claims"], "edited claims")
    same(link["replay"], prior["replay"], "edited replay set")
    same(link["revalidated"], PROVIDERS, "revalidated providers")
    same([link["rebuild"]["directory"], link["rebuild"]["coverage"]],
         [str(w / "rebuilt"), prior["coverage"]], "separate full verification")
    same(link["controls"], ["prior", "wrong-order", "missing-module", "stale-object", "inflated-time",
                            "visible-witness", "lost-replay", "duplicate-replay", "late-recheck"], "reuse controls")
    same(pair["initialBeforeRelink"], True, "original before edit")
    jobs = prior["invocations"]
    cost = sum(jobs[m]["endMs"] - jobs[m]["startMs"] for m in PROVIDERS)
    reuse = dict(prior=str(w / "check-pair"), objects=[[m, jobs[m]["sha256"]] for m in PROVIDERS], avoidedMs=cost)
    same([link["reuse"], pair["initial"]["original"]["providers"], pair["subsequent"]["edited"]["reuse"]],
         [reuse] * 3, "same five B proofs")
    extra = link["invocations"]["revalidateB"]["status"]["elapsedMs"]
    same([pair["providerElaborationOmittedMs"], pair["providerRevalidationMs"]], [cost, extra], "B timing")
    edited = pair["subsequent"]["edited"]
    same(edited["controlReplay"], ["PriorA", "BadClientAB", "Reselect", "Reject", "EditAudit", "EditDependency"],
         "edit controls")
    same([edited["changedSources"], edited["changedNative"], edited["revalidated"]],
         [link["changedSources"], link["changedNative"], PROVIDERS], "edited dependencies")
    negative, bad = reports["test_projected"], reports["bad"]
    rejected, expected = negative["rejected"], projection_controls()
    need(isinstance(rejected, dict), "projection rejections")
    same([negative["schema"], negative["count"], sorted(rejected)],
         ["theseus-projected-reader-controls-1", 53, sorted(expected)], "projection controls")
    for label, reason in expected.items():
        need(isinstance(rejected[label], str) and reason in rejected[label], "projection reason " + label)
    same([len(bad["reports"]), len(bad["invocations"]), bad["invocations"]["Accumulator"]["status"]["exit"]],
         [8, 19, 1], "incompatible control")
    return dict(omittedMs=cost, revalidationMs=extra, priorObjects=reuse["objects"],
                changedSources=link["changedSources"], changedNative=link["changedNative"],
                claims=link["claims"], mismatch=bad["mismatch"])


def verify(out, plan, complete):
    same(read(out / "manifest.json"), plan, "current inputs, revision or commands")
    w = out / "data"
    layout(out, plan["steps"], complete)
    jobs = schedules()
    previous, rows, reports = 0, [], {}
    for step in plan["steps"]:
        name = step["name"]
        folder = out / "log" / name
        result = read(folder / "result.json")
        start, end = result["startNs"], result["endNs"]
        need(type(start) is type(end) is int and 0 < start < end and previous <= start,
             "overlapping or invalid stage " + name)
        previous = end
        same(result, dict(command=step, startNs=start, endNs=end, exit=0, stdout=digest(folder / "stdout"),
                          stderr=digest(folder / "stderr"), artifacts=output_pins(w, step)), "stage " + name)
        need(not (folder / "stderr").stat().st_size, "diagnostics " + name)
        row = dict(name=name, receipt=key(result), wallNs=end-start)
        rows.append(row)
        if name in COUNTS:
            sub = "bad/rejected" if name == "bad" else step["outputs"][0]
            row["childrenMs"] = nested(w / sub / "logs", name, jobs[name], start, end)
        if name.startswith("read-"):
            # Only locally regenerated Python reader commands are executable during check.
            doc = read(folder / "stdout")
            if complete:
                child = subprocess.run(step["argv"], cwd=ROOT, env=plan["environment"], capture_output=True)
                need(child.returncode == 0 and not child.stderr, "independent reader failed " + name)
                same(c.parse(child.stdout, name), doc, "reconstructed report " + name)
            reports[name[5:]] = doc
        elif name == "inspect":
            same(read(folder / "stdout"), [c.recipe(n) for n in SIZES], "inspection")
        elif name == "install-tests":
            install_output((folder / "stdout").read_text().strip("\n").splitlines())
        elif name.startswith("graph-"):
            dependency_output(w, step, (folder / "stdout").read_text())
    for n in SIZES:
        same(snapshot(w / n), snapshot(w / "pair/packages" / n), "created bundle " + n)
        if n != "Both":
            same(snapshot(w / n), snapshot(w / ("only-" + n) / "packages" / n), "isolated bundle " + n)
        src = w / n if n == "B" else w / "edited" / n
        same(snapshot(src), snapshot(w / "edited/installed/packages" / n), "reinstalled bundle " + n)
    verdict = dict(schema=SCHEMA, scope="public-development", acceptance=False,
                   revision=plan["revision"], manifest=key(plan), stages=rows,
                   comparison=crosscheck(w, reports), newBodyCredits=0)
    if complete:
        same(read(out / "index.json"), verdict, "published workflow")
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["plan", "run", "check"])
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out
    need(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -IB")
    need(out.is_absolute() and out.resolve() == out and out.parent.is_dir()
         and not out.is_relative_to(ROOT) and not any(c in str(out) for c in ":\n\r\\"),
         "use a direct absolute external directory")
    plan = context(out)
    if args.action == "plan":
        print(json.dumps(plan, sort_keys=True, indent=2))
        return
    create = args.action == "run"
    if create:
        out.mkdir(mode=0o700)
    lock = os.open(out, os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if create:
            execute(out, plan)
        result = verify(out, plan, complete=not create)
        same(context(out), plan, "inputs during workflow")
        if create:
            write(out / "index.json", result)
        print(json.dumps(result, sort_keys=True, indent=2))
    finally:
        os.close(lock)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"package workflow failed: {exc}")
