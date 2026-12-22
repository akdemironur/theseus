"""Archived build proposals. A separate, optional B0 view is never counted as the B1 registry."""
import os
from pathlib import Path
import re

import b1_coverage as c
import b1_current_build as build
import b1_history_recipes as recipes
import b1_history_snapshot as snapshot
import b1_launch as launch
import b1_panel as panel
import b1_publicroots as public
from b1_coverage import key, need
from b1_current_build import same, digest

ROOT = public.ROOT
SELF = c.BASE + "b1_history.py"
SCHEMA = "theseus.b1-history/1"
KEYS = ["legacy/" + n for n in recipes.BUILDS]
V3 = "legacy/" + recipes.V3


def sources(root, src):
    launch.sources(root, src)
    for module in (recipes, snapshot, launch, panel, public, build):
        need(Path(module.__file__).resolve() == ROOT / module.SELF, "shadowed reader")
    need(Path(__file__).resolve() == ROOT / SELF, "installed history resolver")
    for p in [SELF, recipes.SELF, snapshot.SELF, *recipes.PIN]:
        actual = digest(ROOT / p)
        same(src["files"][p]["sha256"], actual, p)
        if p in recipes.PIN:
            same(actual, recipes.PIN[p], "released recipe")
    expected = [recipes.NAMES[i] for i in (0, 4, 9)]
    same(expected, [*recipes.BUILDS, recipes.V3], "public history stages")


def orders():
    chain = ["legacy/ordinary", *recipes.KEYS, "legacy/generator-checks"]
    return [[a,b] for a,b in zip(chain, chain[1:])]


def select(root, src, reserved, keys):
    sources(root, src)
    same(reserved[build.KEY], build.reservation(src), "required B1 build")
    jobs = []
    for k in keys:
        name = k.removeprefix("legacy/")
        item = recipes.bind(root, src, name)
        same(reserved[k], {f:item[f] for f in ("keys", "lane", "revision", "condition", "policy")}, k)
        jobs.append(item)
    return jobs


def jobs(root, src, reserved):
    return select(root, src, reserved, KEYS)


def snapshot_proposal(root, src, reserved):
    """Only for a separately reviewed policy authorizing the compiled archived B0 view."""
    return select(root, src, reserved, [V3])[0]


def prior(root, src, name, review, previous, lo):
    """Only an authenticated full stage verdict is acceptable. An outer log summary never suffices."""
    reverse = {v:k for k,v in orders()}
    wanted = reverse["legacy/" + name]
    label = wanted.removeprefix("legacy/")
    need(previous["status"] == "checked-observations" and previous["acceptance"] is False,
         "unchecked predecessor")
    need(type(lo) is type(previous["endNs"]) is int and 0 < previous["endNs"] <= lo, "previous stage clock")
    same([previous["review"], previous["revision"], previous["tree"]], [review, src["commit"], src["tree"]],
         "predecessor run")
    receipt = recipes.out(root, label) / "receipt.json"
    same(digest(receipt), previous["observation"], "predecessor receipt")
    need(receipt.stat().st_nlink == 1, "predecessor alias")
    if label == "ordinary":
        same([previous["schema"], previous["stage"]], [public.SCHEMA, label], "ordinary prerequisite")
        anchor = public.steps(root, label)[0]
        job = dict(**public.reservation(src,label), output="legacy-" + label, argv=anchor["argv"], env=anchor["env"])
    else:
        same(previous["key"], wanted, "historical prerequisite")
        job = recipes.bind(root, src, label)
    same(previous["command"], key(job), "predecessor identity")


def prepare(root, src, job, review, context, lo):
    sources(root, src)
    owner, = job["keys"]
    need(owner in [*KEYS, V3], "no inner history reader")
    name = owner.removeprefix("legacy/")
    c.fields(context, "previous current registry historicalJSON currentJSON view" if owner == V3 else "previous preparation")
    same(job, recipes.bind(root, src, name), "stage descriptor")
    need(re.fullmatch("[a-f0-9]{64}", review), "review pin")
    prior(root, src, name, review, context["previous"], lo)
    project = recipes.location(root, name)
    if owner == V3:
        return name, project, None, None
    # Export checks do not authorize any transfer, recheck or assistance jobs.
    seals = context["preparation"]
    launch.external(root, src, review, seals, lo)
    need(seals["endNs"] <= context["previous"]["endNs"], "preparation after predecessor")
    version = project.name
    identity = list(launch.EXPORTS).index(version)
    files = launch.archive(project, seals["exports"][identity]["sourceSha256"])
    return name, project, files, launch.packages(project, seals["pins"])


def compare_snapshot(root, src, review, lo, context):
    """Proposed additional command scope. Never run on the B1 source directory."""
    project = recipes.location(root, recipes.V3)
    current, registry = context["current"], context["registry"]
    same(current["review"], review, "registry build review")
    files = panel.source_map(project)
    # Supervisor supplies approved raw JSON bytes and already authenticated receipts.
    comparison = snapshot.compare(files, context["historicalJSON"], src, context["currentJSON"], current, registry, lo)
    terms = comparison["frozen"]
    view = context["view"]
    need(type(view["startNs"]) is type(view["endNs"]) is int and
         0 < view["startNs"] < view["endNs"] <= lo, "view preparation")
    need(re.fullmatch("[a-f0-9]{64}", view["preparation"]), "view preparation pin")
    cli = project / build.CLI
    need(os.access(cli, os.X_OK), "missing archived binary")
    pins = {p: src["files"][p]["sha256"] for p in launch.PINS}
    same({p: files[p] for p in pins}, pins, "archived dependency list")
    deps = launch.packages(project, pins)
    same(view, dict(schema=SCHEMA + "/approved-b0-view", review=review, root=str(project),
                    revision=terms["revision"], tree=terms["tree"], sources=terms["sources"],
                    cli=digest(cli), objects=key(build.objects(project / panel.LIB, files)),
                    dependencies={k:key(build.objects(p / panel.LIB)) for k,p in deps.items()},
                    preparation=view["preparation"], startNs=view["startNs"], endNs=view["endNs"]),
         "compiled B0 view")
    return dict(comparison=comparison, view=key(view))


def dispatch(root, src, job, review, context, lo):
    name, project, _, deps = prepare(root, src, job, review, context, lo)
    need(not os.path.lexists(root / job["output"]), "occupied output")
    if name == recipes.V3:
        compare_snapshot(root, src, review, lo, context)
    else:
        need(not os.path.lexists(project / ".lake/build") and not any(project.rglob("*.olean"))
             and all(not any((project/".lake/packages"/n).rglob(".lake")) for n in deps), "prebuilt products")
    return recipes.steps(root, name)


def supervisor(root, src, job, review, context, lo, hi):
    name, project, files, deps = prepare(root, src, job, review, context, lo)
    out = recipes.out(root, name)
    planned = recipes.steps(root, name)
    # The public launch helper distinguishes the CLI-copy layout from the no-copy layout.
    layout = "pins" if name == recipes.V3 else "launch-build"
    hashes, inventory = launch.inventory(out, layout, planned)
    logs = public.read_logs(out, planned, hashes)
    costs = public.commands(planned, c.read(out / "commands.json", hashes["commands.json"]), hashes, lo, hi)
    if name == recipes.V3:
        same(logs[0].splitlines(), [snapshot.MATCH], "compiled v3 predicate")
        details = compare_snapshot(root, src, review, lo, context)
        details.update(result=dict(snapshot=snapshot.V3_PIN))
    else:
        same(logs[-1], "", "version digest check")
        details = launch.artifacts(out, project, files, deps, hashes)
        commit, tree = launch.EXPORTS[project.name]
        details.update(sourceRevision=commit, sourceTree=tree, sources=key(files), seals=key(context["preparation"]))
    return dict(schema=SCHEMA, key=job["keys"][0], stage=name, command=key(job), review=review,
                previous=context["previous"]["observation"], revision=src["commit"], tree=src["tree"],
                project=str(project),
                startNs=lo, endNs=hi, exit=0, commands=hashes["commands.json"], artifacts=inventory,
                costs=costs, **details)


def check(root, src, job, review, before, context):
    lo, hi = before["startNs"], before["endNs"]
    expected = supervisor(root, src, job, review, context, lo, hi)
    path = root / job["output"] / "receipt.json"
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "supervisor stamp")
    same(c.read(path, before["sha256"]), expected, "history receipt")
    need(path.stat().st_nlink == 1, "indirect receipt")
    same(digest(path), before["sha256"], "changed receipt")
    return dict(**expected, observation=before["sha256"], status="checked-observations", acceptance=False,
                newBodyCredits=0)
