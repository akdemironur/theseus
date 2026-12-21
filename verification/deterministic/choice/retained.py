"""Read-only comparison of resolution, tape reuse and reopening a local proof.

Supply the original choices, recall, subterm-export, bounded codec object,
editor live and maintenance fresh directories, in that order. Pass --prefix
when the recorded compiler is outside the default elan location. No process
is started. A retained report can be checked again with --against.
Supply --nodes and --lean-path for the public unwrapped commands.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
from check import ROOT, SRC, HERE, digest, read, text, require, same

EXPORT = SRC.parent / "proofdata-export"
DATA = ROOT / "Theseus/Framework/ProofData.lean"
RECALL = DATA.with_name("ProofRecall.lean")
HOOK = c.CHOICE / "MeasuredRecall.lean"
SNAPSHOTS = HERE.parent / "editor/snapshots.py"
CODEC_OBJ = Path("Theseus/Framework/ProofData.olean")
STAGES = ("consumer", "audit", "controls", "replay")
# The accepted v1 buffers, serialized expressions and three #guard_msgs
# controls were reviewed separately. These pins deliberately exclude paths.
PROFILE = {
    "Count": ("d770f340a84fd4cc8d11a72e34a9c80aed0be97ddca9ac9e3d08ebf202f89073",
              "0e2d2aa47c651221be8f444d2d64d916e323115f3c34c7769a908eae2a67bb90",
              "95cbffd18392f1882ee08ee01bc62e9a56ccd13f38b82b0304878ebda7a33417",
              ["Count.Cursor.advance", "Count.Readable.compare", "Count.Replay.Miss.mk"]),
    "Reset": ("685bff7b1657d6f3349cf916ebbf285cf81c1a13fc62861b5ae8e25c4e7b528a",
              "6f4bb9ea0b2571ddc60a297104006c48feb474b86534c0b8c9ac10c676aa3614",
              "ff8b127d7d191d7029e74bd76cb49e53f9f58afd7a6074b3accb925f6ffe4ec5",
              ["OwnerReset.Nested.enter", "OwnerReset.Nested.body", "OwnerReset.Nested.teardown",
               "OwnerReset.Replace.liftReplacement", "OwnerReset.Replay.Retained.mk"]),
}


def reviewed():
    files = [HERE / "check.py", HERE / "reopen.py", DATA, RECALL, HOOK, EXPORT / "Export.lean",
             EXPORT / "prior.py", EXPORT / "export.py", SNAPSHOTS]
    sources = {str(p.relative_to(ROOT)): digest(p) for p in files}
    lines = "".join(f"{v}  {k}\n" for k, v in sources.items())
    same(sha256(lines.encode()).hexdigest(),
         "b53cd69079ea3add68bd4ba7338a65ca77a07bbfad68d6c101211f06409417ce",
         "unreviewed extraction, measurement or validation code")
    return sources


def object_hits(roots, mod):
    rel = mod.replace(".", "/") + ".olean"
    return [p / rel for p in roots if os.path.lexists(p / rel)]


def build(root, codec, paths):
    obj = codec / CODEC_OBJ
    log = codec.parent / "logs/codec-04"
    c.signature(log / "input", [DATA])
    same(text(log / "argv").splitlines(),
         ["lean", "-j1", "-R", ".", "-o", str(obj), str(DATA.relative_to(ROOT))], "codec arguments")
    same([text(log / f) for f in ["status", "stdout", "stderr"]], ["0\n", "", ""], "codec build")
    elapsed = int(text(log / "stop")) - int(text(log / "start"))
    require(0 < elapsed <= 91_000_000_000, "codec duration")
    c.signature(root / "rec02.sha256", [DATA, RECALL, obj])
    c.signature(root / "MeasuredRecall01.sha256", [HOOK, root / "MeasuredRecall.olean"])
    same(text(root / "MeasuredRecall01.lean"), text(HOOK), "measurement hook")
    same([text(root / (n + ".log")) for n in ["rec02", "MeasuredRecall01"]], ["", ""], "setup")
    for mod, expected, recorded in [("Theseus.Framework.ProofData", paths[3], obj),
                                    ("Theseus.Framework.ProofRecall", paths[3], root / "ProofRecall.olean"),
                                    ("MeasuredRecall", root, root / "MeasuredRecall.olean")]:
        target = expected / (mod.replace(".", "/") + ".olean")
        require(object_hits(paths, mod) == [target], "unexpected resolution of " + mod)
        same(digest(target), digest(recorded), "different installed " + mod)
    flags = "lake env lean -j1 -DElab.async=false -R tests/framework/choice -o"
    return dict(codecElapsedNs=elapsed, codec=digest(obj), recall=digest(root / "ProofRecall.olean"),
                recallBuild=c.resource(root / "rec02.time",
                    f"lean -j1 -o {root}/ProofRecall.olean {RECALL.relative_to(ROOT)}"),
                hookBuild=c.resource(root / "MeasuredRecall01.time",
                    f"{flags} {root}/MeasuredRecall.olean {HOOK.relative_to(ROOT)}"))


def prior_run(folder, label, cwd, args, search, **extra):
    cmd = read(folder / (label + ".command.json"))
    env = cmd["env"]
    require(all(isinstance(env[k], str) and env[k] for k in ("HOME", "PATH")), "prior environment")
    expected = dict(HOME=env["HOME"], PATH=env["PATH"], LC_ALL="C.UTF-8", LEAN_NUM_THREADS="1",
                    TMPDIR=str(folder / "tmp"), LEAN_PATH=search, **extra)
    same(cmd, dict(args=args, env=expected, cwd=str(cwd)), "prior or export invocation")
    status = read(folder / (label + ".status.json"))
    elapsed = status["elapsedNs"]
    require(c.nat(elapsed) and 0 < elapsed <= 181_000_000_000, "prior or export duration")
    same(status, dict(exit=0, elapsedNs=elapsed), "prior or export exit")
    same(text(folder / (label + ".stderr")), "", "prior or export stderr")
    return elapsed


def axioms(case):
    return [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in case.roots()]


def snapshot(live, module, expected):
    name = module + "-1"
    source = live / "versions" / (name + ".lean")
    snap = read(live / (name + ".json"))
    final = snap["publications"][-1]
    ticket = dict(uri=(live / "work" / (module + ".lean")).as_uri(), version=1)
    same([snap["connected"], snap["wait"], snap["textHash"], final["uri"], final["version"]],
         [True, ticket, digest(source), ticket["uri"], 1], "version one snapshot " + module)
    same([[d["severity"], d["message"]] for d in final["diagnostics"]],
         [[3, msg] for msg in expected], "editor acceptance " + module)
    return source


def direct_names(rows):
    """Read the ordered constant inventory independently from the two pinned DAGs."""
    names, constants = {}, []
    for index, (kind, *args) in enumerate(rows):
        if kind == "anon":
            names[index] = ""
        elif kind in ("str", "num"):
            name = names[args[0]]
            names[index] = (name + "." if name else "") + str(args[1])
        elif kind == "const":
            constants.append(names[args[0]])
    same(rows[-1], ["lam", 1, 5, len(rows) - 2, 0], "closed unary abstraction")
    same([names[1], rows[5]], ["a", ["const", 4]], "binder shape")
    return list(dict.fromkeys(constants))


def candidate(case, checked, nodes):
    key, ns, side = case.name.lower(), case.namespace, case.side
    dag = nodes / (key + ".dag.json")
    same(digest(dag), PROFILE[case.name][1], "different exported proof")
    same(digest(checked / dag.name), digest(dag), "export reproduction")
    tag, rows = read(dag)
    same(tag, "theseus.expr.1", "DAG format")
    direct = direct_names(rows)
    needed = PROFILE[case.name][3]
    require(set(needed) <= set(direct) and direct[0] == ns + ".Args", "missing primitive dependencies")
    same([n for n in direct if n.startswith("Pair.")], ["Pair." + side.lower()], "wrong prior world")
    require(not any(n.startswith((ns + ".exchanged", "ReceiptCount.", "ReceiptReset."))
                    or n == ns + ".parent" for n in direct), "named earlier solution")
    count = 0 if side == "A" else 4
    binder, pred = ("ready", "Ready") if side == "A" else ("support", "inputs")
    def goal(a):
        return (f"Theseus.Framework.Revalidate.Plan.Checked {ns}.Args {ns}.plan {ns}.law "
                f"({ns}.world {a} Pair.{side.lower()}) ({ns}.prior {a})")
    source = dict(path=["lambda.body", "lambda.body", "let.value"], local="old", outer="a",
                  scope=[ns + ".Args", ns + "." + pred + " #0"], excluded=binder, capturedDeBruijn=[1],
                  consumer="Theseus.Framework.Revalidate.Plan.Checked.exchange", consumerArgument=8,
                  priorGoal=goal("#1"))
    result = dict(schema="theseus.local-export/1", parent=case.roots()[0], owner="Receipt" + case.name,
                  bytes=dag.stat().st_size, type=f"forall (a : {ns}.Args), " + goal("a"), source=source,
                  direct=direct, required=needed, rejectedWorld="Pair.edit" + side,
                  rejectedControls=["ambiguous", "extra binder", "detached"],
                  inlined=[ns + f".exchanged._proof_1_{n+1}" for n in range(count)])
    same(read(checked / (key + ".stdout")), result, "selection, dependencies or controls")
    return dict(result, rows=len(rows), sha256=digest(dag))


def provenance(prior, codec, live, fresh, paths, checked, nodes, wrapped):
    meta = read(live / "session.json")
    book = read(fresh / "envelope.json")
    compiler = str(paths[4].parents[1] / "bin/lean")
    search = os.pathsep.join(map(str, [live / "deps", *paths[:5]]))
    inputs = dict(live=str(live), fresh=str(fresh), compiler=compiler, compilerId=digest(Path(compiler)),
                  envelopeId=digest(fresh / "envelope.json"), search=search, parents={}, objects={})
    same([meta["command"][0], meta["path"], meta["envelope"], meta["scripts"]["snapshots.py"],
          book["environment"]["ids"][compiler], book["environment"]["search"][1:6]],
         [compiler, search, inputs["envelopeId"], digest(SNAPSHOTS), inputs["compilerId"],
          list(map(str, paths[:5]))], "live or fresh provenance")
    modules = ("A B AB BA EditA EditB Compare ReceiptProfiles Count Reset Replace ReuseCount ReuseReset "
               "Observers Accumulator AccumulatorPublic OwnerDestroy Shift").split()
    objects = c.inventory(live / "deps", [m + ".olean" for m in modules])
    for mod in modules:
        obj = mod + ".olean"
        value = objects[obj]
        inputs["objects"][mod] = value
        rec = book["proof"]["modules"][mod]
        expected = digest(fresh / "objects" / obj) if rec.get("fresh") else rec["objectId"]
        hits = object_hits(paths, mod)
        require(not object_hits([codec, paths[5]], mod) and hits and
                all(digest(p) == value == expected for p in hits), "shadowed or stale support " + mod)
    same(inputs["objects"], meta["objects"], "editor support objects")
    snapshots, elapsed = {}, {}
    exported = dict(inputRecord=digest(prior / "priors.json"), codec=digest(codec / CODEC_OBJ),
                    reader=digest(EXPORT / "Export.lean"), compiler=inputs["compilerId"], candidates={})
    for case in c.CASES:
        key, mod, gen = case.name.lower(), "Receipt" + case.name, "Generated" + case.side
        parent, tape = prior / mod, key + ".json"
        for src in [SRC / (mod + ".lean"), SRC.parent / f"edits/Reuse{case.name}.lean"]:
            same(book["proof"]["sources"][str(src.relative_to(ROOT))], text(src), "maintenance source")
        src = snapshot(live, mod, axioms(case))
        native = snapshot(live, gen, [])
        same(text(native), book["native"][case.side]["code"], "original native buffer")
        same(digest(src), PROFILE[case.name][0], "different prior source")
        snapshots.update({mod: digest(src), gen: digest(native)})
        obj = mod + ".olean"
        ids = c.inventory(parent, [mod + ".lean", obj, tape])
        same(ids[mod + ".lean"], digest(src), "prior buffer identity")
        same([text(parent / tape), text(live / "work" / tape), book["plans"][case.side]],
             [text(SRC / tape)] * 3, "prior plan")
        require(not object_hits([codec], mod) and parent not in paths and
                all(digest(p) != ids[obj] for p in object_hits(paths, mod)), "prior object exposed")
        elapsed[mod] = prior_run(prior, mod, parent, [compiler, "-j1", "-R", ".", "-o", obj, mod + ".lean"], search)
        same(text(prior / (mod + ".stdout")).splitlines(), axioms(case), "offline acceptance")
        inputs["parents"][mod] = dict(decl=case.roots()[0], version=1, sourceId=digest(src),
                                      receipt=tape, receiptId=ids[tape], objectId=ids[obj], diagnostics=axioms(case))
        same(text(checked / (key + ".lean")), f"import {mod}\n" + text(EXPORT / "Export.lean"), "reader")
        elapsed[key] = prior_run(checked, key, checked, [compiler, "-j1", "--stdin"],
                                 os.pathsep.join([str(codec), str(parent), search]), THESEUS_ORIGINAL=key)
        exported["candidates"][key] = candidate(case, checked, nodes)
    same(read(prior / "editor-checked.json"), snapshots, "editor hash summary")
    same(read(prior / "priors.json"), inputs, "prior summary")
    same(read(checked / "export.json"), exported, "export summary")
    if wrapped:
        c.signature(prior / "verified.sha256",
                    [*(EXPORT / n for n in ("Export.lean", "README.md", "export.py", "prior.py")),
                     prior / "count.dag.json", prior / "reset.dag.json", prior / "priors.json", checked / "export.json"])
    return dict(inputs=inputs, snapshots=snapshots, export=exported, elapsedNs=elapsed,
                exportId=digest(checked / "export.json"))


def consumer(case, old, reuse, reopened):
    """Undo exactly the hook import and the proof at the unchanged local let."""
    start = f"  have old : Plan.Checked law (world a Pair.{case.side.lower()}) (prior a) :="
    end = "  have current : Plan.Matches "
    _, rest = old.split(start + " by\n")
    proof, _ = rest.split(end)
    require("intro facts" in proof and reopened.startswith("import MeasuredRecall\n"), "local boundary")
    key = case.name.lower()
    prefix, suffix = reopened.split(start + f'\n    reopen_file% "{key}.dag.json" a\n' + end)
    restored = prefix.replace("import MeasuredRecall\n", "import Measured\n", 1)
    same(restored + start + " by\n" + proof + end + suffix, reuse, "unreviewed consumer difference")
    return sha256(proof.encode()).hexdigest()


def parent_span(raw, root, helpers):
    # Both replay/validation pairs are charged. Only disjoint kernel
    # intervals escape elaboration. Ignore neither the remaining helper
    # nor the gaps between load, argument elaboration and checking.
    labels = [root + f"._proof_{i+1}" for i in range(helpers)] + [root]
    stages = ["replay", "validation"] * 2 + ["checking"] * helpers + ["expression", "checking", "install"]
    seq, start, stop = raw["intervals"], raw["start"], raw["stop"]
    same([e["phase"] for e in seq], stages, "unexpected phase or helper count")
    require(c.nat(start) and c.nat(stop) and start < stop < 2**53, "invalid command clock")
    costs = dict.fromkeys(c.PHASES, 0)
    cursor, charged = start, 0
    for event in seq:
        a, b, phase = event["start"], event["stop"], event["phase"]
        same(event, dict(start=a, stop=b, phase=phase, ok=True), "failed interval")
        require(c.nat(a) and c.nat(b) and start <= a < b <= stop, "interval bounds")
        if phase in costs:
            costs[phase] += b - a
        if phase == "checking":
            charged += a - cursor
            cursor = b
    expr, kernel, install = seq[-3:]
    clock = expr["start"]
    for event in seq[:-3]:
        require(clock <= event["start"] < event["stop"] <= expr["stop"], "overlap or bad event order")
        clock = event["stop"]
    require(expr["stop"] <= install["start"] <= kernel["start"] < kernel["stop"] <= install["stop"],
            "invalid installation")
    costs.update(raw=stop - start, elaboration=charged + stop - cursor)
    same(raw, dict(schema="theseus.command-cost/2", name=root, ok=True, split=True, start=start, stop=stop,
                   kernelLabels=[f"typechecking declarations [{n}]" for n in labels], intervals=seq, **costs),
         "incorrect split, labels or counters")
    pairs = {key: {e["phase"]: e["stop"] - e["start"] for e in events}
             for key, events in [("receipt", seq[:2]), ("local", seq[2:4])]}
    return dict(name=root, kernel=labels, costs=costs, intervals=seq, start=start, stop=stop, charges=pairs)


def commands(log, case, helpers):
    lines = log.splitlines()
    same(lines[1::2], axioms(case), "assumption coverage")
    require(len(lines) == 4, "unexpected command or search trace")
    rows = list(map(c.parse, lines[::2]))
    parent = parent_span(rows[0], case.roots()[0], helpers)
    observer = c.spans(rows[1], case.roots()[1], "observer", 0)
    require(parent["stop"] <= observer["start"], "overlapping roots")
    return rows, [parent, observer]


def delta(before, after):
    def diff(x, y):
        return {k: x[k] - y[k] for k in c.COSTS}
    totals = diff(before["costs"], after["costs"])
    per_root = {}
    for x, y in zip(before["commands"], after["commands"], strict=True):
        same(x["name"], y["name"], "comparison roots")
        per_root[x["name"]] = diff(x["costs"], y["costs"])
    same(totals, {k: sum(v[k] for v in per_root.values()) for k in c.COSTS}, "root reconciliation")
    return dict(costs=totals, byRoot=per_root, candidateVisits=before["candidates"] - after["candidates"])


def trial(case, paths, prior, candidate, baseline, choices, nodes, wrapped):
    root = paths[5]
    key, name = case.name.lower(), case.name
    folder = root / (name + "-01")
    mods = [pre + name for pre in ["Measured", "Check", "Negative"]]
    active, audit, negative = mods
    tape, dag = key + ".json", key + ".dag.json"
    ids = c.inventory(folder, ["inputs.json", "checked.json", tape, dag, "invalid.dag.json",
                               *(s + ext for s in STAGES for ext in (".json", ".log", ".err")),
                               *(m + ext for m in mods for ext in (".lean", ".olean"))])
    for mod in mods:
        require(not object_hits(paths, mod), "unexpected object before compile")
        with (folder / (mod + ".olean")).open("rb") as stream:
            require(stream.read(14) == b"olean\x04\x014.37.1\0", "object format")
    require(len({ids[m + ".olean"] for m in mods}) == len(mods), "duplicate object")
    # c.check established the typed applications, observer independence,
    # primitive dependency checks and forbidden-provider audit for both arms.
    same(ids[audit + ".lean"], case.audit_sha, "dependency audit")
    for arm in c.ARMS:
        other = baseline[arm]["artifacts"]
        same(ids[audit + ".olean"], other[audit + ".olean"], "different audited application")
        require(ids[active + ".olean"] != other[active + ".olean"], "consumer object copied")
    same(ids[negative + ".lean"], PROFILE[name][2], "negative controls changed")
    same(ids[dag], candidate["sha256"], "not the extracted prior")
    require((folder / "invalid.dag.json").read_bytes() == (folder / dag).read_bytes()[:32], "invalid control input")
    same(ids[tape], baseline["reuse"]["artifacts"][tape], "changed choice receipt")
    mod = "Receipt" + name
    local = consumer(case, text(prior / mod / (mod + ".lean")),
                     text(choices / (name + "-reuse-01") / (active + ".lean")), text(folder / (active + ".lean")))
    extra = [HERE / "reopen.py", nodes / dag, root / "MeasuredRecall.olean",
             paths[3] / CODEC_OBJ, paths[3] / "Theseus/Framework/ProofRecall.olean"]
    pins = {k: v for k, v in baseline["inputs"].items()
            if Path(k).name not in ("ChoiceMode.olean", "ChoiceTrace.olean")}
    pins.update({str(p): digest(p) for p in extra})
    same(read(folder / "inputs.json"), pins, "recorded consumer inputs")
    outer = None
    if wrapped:
        c.signature(folder.with_suffix(".sha256"), [c.TOOLS[0], extra[0], DATA, RECALL, c.TOOLS[1], HOOK, c.TOOLS[2]])
        cmd = f"lake env python3 -I -B verification/deterministic/choice/reopen.py {name} {nodes} {folder}"
        outer = c.resource(folder.with_suffix(".time"), cmd)
        same(text(folder.with_suffix(".err")), "", "wrapper diagnostic")
    times = {}
    for stage in STAGES:
        row = read(folder / (stage + ".json"))
        # The controls have the same invocation contract as a separate audit.
        if stage == "controls":
            times[stage] = c.invocation(row, "audit", [active, negative], folder, paths)
        else:
            times[stage] = c.invocation(row, stage, mods, folder, paths)
        same(text(folder / (stage + ".err")), "", "unexpected stderr")
    if outer:
        require(sum(times.values()) <= (outer["wallCs"] + 1) * 10_000_000, "child wall time exceeds wrapper")
    for stage in ("audit", "controls"):
        same(text(folder / (stage + ".log")), "", stage + " diagnostics")
    replay = text(folder / "replay.log").splitlines()
    same(replay, ["replaying " + m for m in reversed(mods)], "missing or extra replay")
    helpers = case.helpers - len(candidate["inlined"])
    raw, measured = commands(text(folder / "consumer.log"), case, helpers)
    # For these two development instances the unchanged tape incurs
    # exactly the same charges as in reuse. Check the two marked loads
    # separately so redistributing a total between them cannot pass.
    charges = measured[0]["charges"]
    for phase in ("replay", "validation"):
        same(charges["receipt"][phase], baseline["reuse"]["costs"][phase], "changed tape charge")
        same(charges["receipt"][phase] + charges["local"][phase], measured[0]["costs"][phase],
             "missed local charge")
    same(read(folder / "checked.json"), dict(case=name, bytes=candidate["bytes"], commands=raw,
         candidates=0, replay=mods, savingsCredit=False), "reopened summary")
    if outer:
        same(text(folder.with_suffix(".out")), f'{name} {candidate["bytes"]} {raw[0]["elaboration"]}\n',
             "wrapper summary")
    result = dict(costs={k: sum(m["costs"][k] for m in measured) for k in c.COSTS},
                  candidates=0, commands=measured, artifacts=ids, replay=replay, inputs=pins,
                  oldProofBody=local, stageElapsedNs=times, outer=outer, savingsCredit=False,
                  negative=["different typed inputs", "invalid proof data", "nonlocal filename"])
    return dict(retained=result, selected=baseline["selected"], ordinals=baseline["ordinals"],
                priorInlined=candidate["inlined"], baselineHelperCount=case.helpers,
                retainedHelperCount=helpers, resolveMinusRetained=delta(baseline["resolve"], result),
                reuseMinusRetained=delta(baseline["reuse"], result))


def public_setup(root, codec, paths):
    """Public workflow supplies the installed libraries and a dedicated hook."""
    observed = {}
    for module, location in (("Theseus.Framework.ProofData", paths[3]),
                             ("Theseus.Framework.ProofRecall", paths[3]),
                             ("MeasuredRecall", root)):
        target = location / (module.replace(".", "/") + ".olean")
        require(object_hits(paths, module) == [target], "shadowed support " + module)
        observed[module] = digest(target)
    require(c.regular(codec / CODEC_OBJ).read_bytes().startswith(b"olean\x04\x014.37.1\0"), "codec source pins")
    same(digest(codec / CODEC_OBJ), observed["Theseus.Framework.ProofData"], "different codec source pins")
    return dict(installed=observed, buildsMeasured=False)


def check(choices, recall, prior, codec, live, fresh, prefix=None, lean_path=None,
          instrument_build=None, nodes=None):
    sources = reviewed()
    choices, recall, prior, codec, live, fresh = map(c.canonical, (choices, recall, prior, codec, live, fresh))
    baseline = c.check(choices, prefix, lean_path, instrument_build)
    paths = list(map(Path, baseline["leanPath"].split(os.pathsep)))
    wrapped = nodes is None
    require(fresh / "objects" in paths and recall not in paths, "unexpected maintenance or recall root")
    if wrapped:
        require(paths[5] == choices, "unexpected original choices root")
        checked, nodes = prior / "checked", prior
    else:
        require(lean_path is not None, "supply the original probe --lean-path with --nodes")
        checked = nodes = c.canonical(nodes)
        require(not any(p in paths for p in (prior, checked)), "prior or export on consumer search path")
        present = {p.name for p in recall.iterdir()}
        same(sorted(present), ["Count-01", "MeasuredRecall.olean", "Reset-01"], "unexpected public job file")
    paths.insert(5, recall)
    # The added search root must not replace any of the choice probe's imports.
    for case in c.CASES:
        for mod in baseline["cases"][case.name]["observedObjects"]:
            require(not object_hits([recall], mod), "shadowed prerequisite " + mod)
    setup = (build if wrapped else public_setup)(recall, codec, paths)
    info = provenance(prior, codec, live, fresh, paths, checked, nodes, wrapped)
    cases = {case.name: trial(case, paths, prior, info["export"]["candidates"][case.name.lower()],
                              baseline["cases"][case.name], choices, nodes, wrapped) for case in c.CASES}
    return dict(schema="theseus.retained-review/1", sources=sources, prior=info, setup=setup,
                choices=baseline, cases=cases, leanPath=os.pathsep.join(map(str, paths)), savingsCredit=False,
                scope=["Checks log consistency and present object identities. Unpinned outputs lack execution provenance.",
                       "Single development records. Differences are baseline minus reopened.",
                       "Both replay and validation pairs enter elaboration. The charge split counts only marked events.",
                       "Only explicit candidate visits are counted. No credit for omitted auxiliaries.",
                       "Outer timing includes controls only for reopening. Child records report elapsed time only.",
                       "Chronology checks use command intervals and invocation records. No global stage timestamps.",
                       "Read-only consistency and reviewed dependency checks. No new execution or full import audit."])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("choices", "recall", "prior", "codec", "live", "fresh"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--prefix", type=Path)
    parser.add_argument("--lean-path", help="independent original choices search path, before adding recall")
    parser.add_argument("--instrument-build", type=Path)
    parser.add_argument("--nodes", type=Path, help="public export directory containing export.json and both DAGs")
    parser.add_argument("--against", type=Path)
    args = vars(parser.parse_args())
    previous = args.pop("against")
    try:
        result = check(**args)
        if previous:
            same(result, read(previous), "retained report differs")
        print(json.dumps(result, sort_keys=True, indent=2))
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError) as err:
        sys.exit(f"retained review failed: {err}")
