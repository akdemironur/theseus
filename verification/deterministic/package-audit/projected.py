"""Read-only cross-check of the projected AB consumer across the commuting edit.

Pass ORIGINAL_PROJECT ORIGINAL_OUTPUT EDITED PROJECTION. No prover, compiler,
importer or package commands run. Use the trusted local verifier checkout.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import relink as r
from check import canonical, digest, need, read, regular, same

EDIT_DIR = c.HERE.parent / "edit-package"
DERIVED = c.ROOT / "tests/framework/derived"
CONTROL = c.ROOT / "tests/framework/edited"
EXTRA = ["PriorA", "BadClientAB", "Reselect", "Reject", "EditAudit", "EditDependency"]
VISIBLE = ["AccumulatorPublic", "AccumulatorClient", "OwnerPublic", "OwnerClient",
           "OwnerLifetime", "CombinedClient", "tests.framework.invoke.Region",
           "tests.framework.invoke.PairScope", "tests.framework.invoke.Cursor",
           "tests.framework.invoke.Compose", "CombinedBindings", *c.TOOLS]
NATIVE = ["AB", "BA", "ClientAB", "ClientBA"]
PUBLIC = VISIBLE + NATIVE
STAGES = {"open": ["DerivedShape", "DerivedCombined", "ProjectedOpen"],
          "link": ["BridgeMode", "BridgeLink", "BridgeControls"],
          "results": ["BridgeResults", "ProjectedEdit"]}
MODULES = [m for group in STAGES.values() for m in group]
INITIAL = dict(STAGES, results=["BridgeResults", "ProjectedOriginal"])
FILES = ["command.json", "status.json", "stdout", "stderr"]
CONSUMER = "DerivedPair.Consumer"
ENDPOINTS = ["outcome", "verified", "safe", "witness", "linked", "lookup", "caller", "installed"]
HEADS = ["Combined.Install.specAB", "Combined.Install.lifeAB", "Combined.Install.stableAB",
         "Eq.refl", "Eq.refl", "Owner.Native.Installed.ops", "Combined.Install.active",
         "Combined.Install.destroyAB", "Combined.Install.declareAB"]


def obj(m):
    return m.replace(".", "/") + ".olean"


def current(m):
    return regular((EDIT_DIR if m.startswith("Projected") else DERIVED) / (m + ".lean"))


def imports(path):
    text = regular(path).read_text()
    deps = re.findall(r"^import ([A-Za-z0-9_.]+)$", text, re.M)
    lines = text.splitlines()
    same(lines[:len(deps)], ["import " + m for m in deps], "imports " + path.name)
    need(deps and not any(re.match(r"\s*(?:(?:public|meta)\s+)*import\b", s)
                          for s in lines[len(deps):]), "unsupported imports " + path.name)
    return deps


def olean(path):
    with regular(path).open("rb") as f:
        head = f.read(16)
    need(head.startswith(b"olean") and head[7:].startswith(b"4.37.1\0"), "object " + path.name)
    return digest(path)


def control_inputs(edit, prior, modules, prior_files):
    """Bind the two generated controls to their exact source trees and translated terms."""
    extra = edit / "controls"
    files = [obj(m) for m in EXTRA] + ["replay.log"]
    c.exact(extra, files + ["PriorA.lean", "BadClientAB.lean", "expected", "checked.sha256"])
    hashes = {s: (olean if s.endswith(".olean") else digest)(extra / s) for s in files}
    expected = "".join(f"{hashes[s]}  {extra / s}\n" for s in sorted(files))
    same(regular(extra / "checked.sha256").read_text(), expected, "control manifest")
    r.replayed(regular(extra / "replay.log").read_text(), EXTRA)
    same(regular(extra / "expected").read_text(), "".join(f"replaying {m}\n" for m in sorted(EXTRA)),
         "control replay plan")
    trees = [p for p in prior_files if p.startswith("examples/") or
             p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    for directory, name, original, base in [("original", "PriorA", "A", prior),
                                             ("incompatible", "BadClientAB", "ClientAB", edit / "work")]:
        folder = edit / directory
        c.exact(folder, trees)
        for p in trees:
            if name == "BadClientAB" and p == r.EDIT:
                src = regular(prior / p).read_bytes()
                before = b"value = value + 1;"
                need(src.count(before) == 1, "changed incompatible control site")
                need(regular(folder / p).read_bytes() == src.replace(before, b"value = 2 + value;"),
                     "unapproved incompatible source")
            else:
                same(digest(folder / p), prior_files[p], "control input " + p)
        unit = modules[original]
        decl = "Pair." + name[0].lower() + name[1:]
        translated = extra / (name + ".lean")
        c.native(translated, dict(unit, decl=decl), folder)
        expected = regular(base / "native" / (original + ".lean")).read_text().replace(unit["decl"], decl)
        if name == "BadClientAB":
            expected = expected.replace(digest(base / r.EDIT), digest(folder / r.EDIT))
            site = f'atLoc := "{r.EDIT}:12:13" }}\n' + " " * 36
            need(expected.count(site + "1)") == 1, "changed AB literal site")
            expected = expected.replace(site + "1)", site + "2)")
        need(regular(translated).read_text() == expected, "unexpected translation " + name)
        hashes[translated.name] = digest(translated)
    return hashes


def provenance(project, prior, edit, prefix):
    """Follow the original build and its exact relink, without relying on a saved report."""
    work = edit / "work"
    old = c.expectations("Both")
    edited, paths = r.approved(edit / "source", old)
    original = c.installed(project, "Both", old)
    plans, files, deps = c.installed(edit / "installed", "Both", edited)
    same(deps, original[2], "edited import graph")
    previous = c.check_output(prior, prefix, *original, old, False)
    claims = r.check_inventory(prior, work, previous, edited, files)
    reuse = r.transition_claim(prior, previous)
    same(read(work / "reuse.json"), reuse, "authorized reuse")
    link = r.logs(prior, work, prefix, plans, previous)
    native = {u["mod"]: u for p in plans for u in p["translations"]}
    controls = control_inputs(edit, prior, native, previous["inventory"])
    sources = [EDIT_DIR / "Projection.lean", EDIT_DIR / "workflow.sh", EDIT_DIR / "incompatible.patch",
               r.PATCH, *(CONTROL / (m + ".lean") for m in EXTRA[2:])]
    details = dict(changedSources=paths, changedNative=link["changedNative"], claims=claims,
                   relinkStartMs=min(j["status"]["startMs"] for j in link["invocations"].values()),
                   revalidationMs=link["invocations"][r.REPLAY]["status"]["elapsedMs"],
                   reuse=reuse, revalidated=link["revalidated"], replay=link["replay"],
                   controls=controls, controlReplay=EXTRA,
                   sourcePins={str(p.relative_to(c.ROOT)): digest(p) for p in sources})
    return details, plans, deps, link["invocations"]["replay"]["status"]["endMs"]


def environment(work, plans, deps, edited):
    native = [u["mod"] for p in plans for u in p["translations"]]
    roles = {m: role for p in plans for role, m, _ in c.units(p)}
    deps.update({m: imports(work / (m.replace(".", "/") + ".lean")) for m in c.TOOLS})
    deps.update({m: [] for m in native})
    roles.update({m: "native" for m in native})
    roles.update({m: "tool" for m in c.TOOLS})
    if edited:
        deps.update({m: imports(CONTROL / (m + ".lean")) for m in EXTRA[2:]})
        deps.update({m: [] for m in EXTRA[:2]})
        roles.update({m: "control" for m in EXTRA})
    for m in PUBLIC:
        need(roles[m] in {"public", "selector", "native", "tool"}, "provider in public scope")
    return roles, deps


def jobs(work, stages, controls):
    link = ["objects", work / "proofs", work / "native"]
    dirs = {"open": ["objects", "public"], "link": link,
            "results": [*link, work / "witness", *controls]}
    for role, names in stages.items():
        for m in names:
            path = "objects/" + obj(m)
            yield role, m, "lean", ["-j1", "-R", "src", "-o", path, "src/" + m + ".lean"], dirs[role], path
        yield role, "check-" + role, "leanchecker", ["-v", *names], dirs[role], None


def closure(graph, root, allowed):
    """Read direct local source imports and enforce visibility throughout each closure."""
    seen = set()
    def visit(m):
        if m in seen or m.split(".")[0] in c.EXTERNAL:
            return
        need(m in allowed and m in graph, f"invisible or late dependency {root} -> {m}")
        seen.add(m)
        for dep in graph[m]:
            visit(dep)
    visit(root)
    return sorted(seen - {root})


def reference(args, *, initial=None):
    prior, edit = args.original_output, args.edited
    if initial is None:
        base, plans, deps, stop = provenance(args.original_project, prior, edit, args.prefix)
        work, out, stages = edit / "work", args.projection, STAGES
        controls = [edit / "controls"]
        origin = dict(edit=str(edit))
    else:
        old = c.expectations("Both")
        plans, files, deps = c.installed(args.original_project, "Both", old)
        report = c.check_output(prior, args.prefix, plans, files, deps, old, False)
        stop = report["invocations"]["replay"]["endMs"]
        base = dict(replay=report["replay"], claims=read(prior / "verified.json"),
                    providers=r.transition_claim(prior, report))
        work, out, stages = prior, initial, INITIAL
        controls = []
        origin = dict(project=str(args.original_project), build=str(prior))
    roles, graph = environment(work, plans, deps, initial is None)
    modules = [m for group in stages.values() for m in group]
    roots = c.search_roots(args.prefix)
    need(len(set(roles) | set(modules)) == len(roles) + len(modules), "module collision")
    for m in [*EXTRA, *MODULES, "ProjectedOriginal"]:
        need(not any(os.path.lexists(d / obj(m)) for d in roots), "shadowed module " + m)
    graph.update({m: imports(current(m)) for m in modules})
    visible = {}
    done = set()
    for role, names in stages.items():
        allowed = set(PUBLIC) if role == "open" else {
            m for m, r0 in roles.items() if role == "results" or r0 not in ("witness", "control")}
        for m in names:
            visible[m] = closure(graph, m, allowed | done | {m})
            done.add(m)
    same(visible["ProjectedOpen"], sorted(PUBLIC + STAGES["open"][:2]), "open import closure")
    required = {"CombinedWitness", "ProjectedOpen", "BridgeResults"}
    if initial is None:
        required.update(["Reject", "Reselect", "PriorA", "BadClientAB"])
    need(required <= set(visible[modules[-1]]), "missing application dependency")
    manifest = dict(origin, public=[obj(m) for m in PUBLIC], roles=list(stages.values()),
                    sources=[[m, digest(current(m))] for m in modules])
    public = {}
    for m in PUBLIC:
        leaf = obj(m)
        source = work / ("native" if m in NATIVE else "proofs") / leaf
        dest = out / "public" / leaf
        need(not regular(source).samefile(regular(dest)), "aliased public object " + m)
        public[m] = dict(role=roles[m], origin=str(source), sha256=digest(source))
    return dict(base=base, public=public, inputs=manifest, imports={m: graph[m] for m in modules},
                closures=visible, stop=stop, out=out, roots=roots, modules=modules,
                jobs=list(jobs(work, stages, controls)))


def collect(ref):
    out = ref["out"]
    members = ["inputs.json", "projected.json", *("public/" + obj(m) for m in PUBLIC),
               *("src/" + m + ".lean" for m in ref["modules"]),
               *("objects/" + obj(m) for m in ref["modules"])]
    records = {}
    for _, name, *_ in ref["jobs"]:
        loc = out / "logs" / name
        members.extend(f"logs/{name}/{s}" for s in FILES)
        records[name] = dict(command=read(loc / "command.json"), status=read(loc / "status.json"),
                             stdout=regular(loc / "stdout").read_text(), stderr=regular(loc / "stderr").read_text())
    c.exact(out, members)
    return dict(inputs=read(out / "inputs.json"), modules=read(out / "projected.json"), records=records,
                inventory={s: (olean if s.endswith(".olean") else digest)(out / s) for s in members})


def expected_trace(m):
    if m in ("DerivedCombined", "BridgeLink"):
        named = "Combined" if m == "DerivedCombined" else "InstallCombined"
        plan = c.integrated("tests.framework.invoke." + named)
        invocation = c.parse(c.encoded(plan[0]).replace(b"InvokeCases.CombinedAB", CONSUMER.encode()), m)
        if m == "DerivedCombined":
            return [invocation]
        return [invocation, "contract bridge Shape.requireOwners to Combined.Declare", plan[1]]
    if m == "BridgeControls":
        return ["contract bridge Shape.requireOwners to Declare", HEADS]
    if m == "BridgeResults":
        return ["matched " + CONSUMER + "." + n for n in ENDPOINTS]
    return []


def audit(m, text):
    """Reject interleaved, omitted, reordered or extra traces and unqualified roots."""
    source = current(m).read_text()
    lines = text.splitlines()
    trace = []
    for expected in expected_trace(m):
        need(lines, "missing trace at " + m)
        line = lines.pop(0)
        evidence = line if isinstance(expected, str) else c.parse(line, m)
        same(evidence, expected, "trace " + m)
        trace.append(evidence)
    result = c.audit_text(m, source, "\n".join(lines), set())
    namespace = {"ProjectedOpen": "ProjectedOpen", "ProjectedEdit": "ProjectedEdit",
                 "ProjectedOriginal": "ProjectedOriginal",
                 "BridgeResults": "DerivedPair.Bridge"}.get(m, "DerivedPair")
    claims = [n if n.startswith("Edited.") else namespace + "." + n
              for n in re.findall(r"^#print axioms (\S+)", source, re.M)]
    same(result["axioms"], [[n, ["propext", "Classical.choice", "Quot.sound"]] for n in claims],
         "axiom report " + m)
    return dict(trace=trace, axioms=result["axioms"])


def verify(ref, data):
    same(data["inputs"], ref["inputs"], "projected inputs")
    same(data["modules"], ref["modules"], "completion marker")
    inventory = data["inventory"]
    for m, sha in ref["inputs"]["sources"]:
        same(inventory["src/" + m + ".lean"], sha, "consumer source " + m)
    for m, p in ref["public"].items():
        same(inventory["public/" + obj(m)], p["sha256"], "edited public object " + m)
    same(sorted(data["records"]), sorted(j[1] for j in ref["jobs"]), "job set")
    start = ref["stop"]
    jobs_checked, audits, replay, costs = {}, {}, [], {role: Counter() for role in STAGES}
    for job in ref["jobs"]:
        role, name, cmd, argv, _, artifact = job
        entry = data["records"][name]
        same(entry["command"], r.command(ref["out"], ref["roots"], job), "command " + name)
        same(entry["stderr"], "", "stderr " + name)
        sha = inventory[artifact] if artifact else None
        status = entry["status"]
        start = r.chronology(status, start, sha, name)
        if cmd == "leanchecker":
            r.replayed(entry["stdout"], argv[1:])
            replay.extend(argv[1:])
        else:
            audits[name] = audit(name, entry["stdout"])
        costs[role][cmd] += status["elapsedMs"]
        jobs_checked[name] = dict(role=role, invocation=entry["command"], artifact=artifact, status=status)
    same(replay, ref["modules"], "projection replay")
    origin = "edited" if "edit" in ref["inputs"] else "original"
    return dict({origin: ref["base"]}, schema="theseus-projected-consumer-1", output=str(ref["out"]),
                inputs=data["inputs"], opening=ref["public"], imports=ref["imports"],
                closures=ref["closures"], invocations=jobs_checked, audit=audits,
                inventory=inventory, childMs=costs, replay=replay, newBodyCredits=0)


def compare(first, second, *, ordered=False):
    """Compare independently verified selections from the same two local package builds."""
    same(second["edited"]["reuse"], first["original"]["providers"], "B proof origins")
    same(first["original"]["claims"], second["edited"]["claims"], "package claims")
    same(first["original"]["replay"], second["edited"]["replay"], "package replay plan")
    need(first["output"] != second["output"], "shared projection output")
    before, after = first["inputs"], second["inputs"]
    same(before["build"], second["edited"]["reuse"]["prior"], "prior build")
    same(before["public"], after["public"], "opening inputs")
    same(before["sources"][:-1], after["sources"][:-1], "changed caller or bridge")
    common = MODULES[:-1]
    same([m for m, _ in before["sources"]], common + ["ProjectedOriginal"], "initial sources")
    same([m for m, _ in after["sources"]], common + ["ProjectedEdit"], "edited sources")
    for m in common:
        for field in ("imports", "closures", "audit"):
            same(first[field][m], second[field][m], field + " across edit " + m)
    changed = []
    for m in PUBLIC:
        a, b = first["opening"][m], second["opening"][m]
        same(a["role"], b["role"], "opening role " + m)
        need(a["origin"] != b["origin"], "shared opening path " + m)
        if a["sha256"] != b["sha256"]:
            changed.append(m)
    same(changed, NATIVE, "changed public objects")
    end = first["invocations"]["check-results"]["status"]["endMs"]
    start = second["edited"]["relinkStartMs"]
    if ordered:
        need(end <= start, "initial consumer must finish before relink")
    return dict(schema="theseus-projected-comparison-1", common=common, changedOpening=changed,
                initialFinishMs=end, relinkStartMs=start, initialBeforeRelink=end <= start,
                providerElaborationOmittedMs=second["edited"]["reuse"]["avoidedMs"],
                providerRevalidationMs=second["edited"]["revalidationMs"],
                initial=first, subsequent=second, newBodyCredits=0)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("original_project", "original_output", "edited", "projection"):
        parser.add_argument(key, type=canonical)
    parser.add_argument("--prefix", type=canonical, default=c.default_prefix())
    parser.add_argument("--initial", type=canonical, help="initial projected caller directory")
    parser.add_argument("--ordered", action="store_true", help="require initial checking before relink")
    args = parser.parse_args()
    if args.ordered and args.initial is None:
        parser.error("--ordered requires --initial")
    return args


if __name__ == "__main__":
    try:
        args = arguments()
        ref = reference(args)
        result = verify(ref, collect(ref))
        if args.initial is not None:
            old = reference(args, initial=args.initial)
            result = compare(verify(old, collect(old)), result, ordered=args.ordered)
        print(json.dumps(result, sort_keys=True, indent=2))
    except (ValueError, KeyError, IndexError, TypeError, OSError) as exc:
        sys.exit(f"projection audit failed: {exc}")
