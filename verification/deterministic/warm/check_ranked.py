"""Read the two ranked command arms. No Lean, replay, audit or acceptance run.

The serialized terms and export messages are pinned to the reviewed proof
profile. Use --against to compare a separately retained report, including
the observed objects. Logs alone do not authenticate compiler execution.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sources as src
import check_observer as observer
from check import CASES, COSTS, ROOT, SRC, canonical, digest, inventory, nat, parse, read, require, same, text

ARMS = ("declaration", "subproof")
FLAGS = ["lean", "-j1", "-DElab.async=false"]
RANKED = SRC.parent / "ranked"
# Binder spellings and DAG sharing matter. A different extraction needs review.
PROOFS = {
    "count.dag.json": "e925ed8e862039b95693c2a5d3cafbdb430070b761ee40d765fc7d6eadcc3c01",
    "reset.dag.json": "c3dd7b12aa49b3eb47e383bdd299c1ba3912c9e570ed46e5fe146ed1ffec2a23",
    "getterA.dag.json": "b32443a10379babe82df6c433d0d45a8d1fdf3bf013609dd13e225897b975eef",
    "getterB.dag.json": "96b24261bac917c47c040221affbc2e6b5273b818bb1400ed9441fe44b13a380",
}
EXPORT = {
    "Count": "dd11cf95da75aef2af3dcbb0573239188d3c8940a2faed7ef1c2bfee773bbf7c",
    "Reset": "588373fa62569c7f1a8db8216c4e1e1a6e9e1aa616cf6c2227529fe409c7fe7a",
    "getters": "a3b0ea052ba756f6c475206333187753e0987b38a078dbdf2e77217bea59dbae",
}


def support(root, prior):
    shared = root / "support"
    config = read(root / "support.json")
    base, pins = canonical(config["base"]), config["files"]
    # Exclude path-dependent EditInputs from the portable identity. Still
    # check the actual link and bytes for that object against this job.
    stable = {k: v for k, v in pins.items() if k != "EditInputs.olean"}
    same(sha256(json.dumps(stable, sort_keys=True).encode()).hexdigest(),
         "8e7bfbe43eb52cdb7e47ebc5d619f73a859fd64afd099e345d30daeb8054d0ae", "different support closure")
    extras = {"Rank" + c.name + ext for c in CASES for ext in (".lean", ".olean")}
    actual = {str(p.relative_to(shared)) for p in shared.rglob("*") if p.is_symlink() or not p.is_dir()}
    require(actual == pins.keys() | extras and "EditInputs.olean" in pins, "unexpected shared module")
    for rel, pin in pins.items():
        p = shared / rel
        require(p.is_symlink() and p.readlink() == base / rel and digest(base / rel) == pin,
                "changed dependency " + rel)
    links = {p.name for p in shared.iterdir() if p.suffix != ".lean"}
    own = {"Measured" + c.name + ext for c in CASES for ext in (".lean", ".olean")}
    require({p.name for p in prior.iterdir()} == links | own, "unexpected producer module")
    for name in links:
        require((prior / name).readlink() == shared / name, "shadowed input " + name)
    return digest(root / "support.json")


def command(root, times, logs, tag, cwd, args, search, **extra):
    path = root / logs
    cmd = read(path / (tag + ".cmd"))
    home = read(root / "certs/RankCount.cmd")["env"]
    require(all(isinstance(home[k], str) and home[k] for k in ("PATH", "HOME")), "empty environment")
    env = dict(HOME=home["HOME"], PATH=home["PATH"], LEAN_PATH=str(search), LEAN_NUM_THREADS="1",
               ELAN_TOOLCHAIN=text(ROOT / "lean-toolchain").strip(), LC_ALL="C.UTF-8", **extra)
    same(cmd, dict(args=list(map(str, args)), cwd=str(cwd), env=env, timeout=240), "command " + tag)
    report = read(path / (tag + ".status"))
    duration = report["elapsedNs"]
    require(nat(duration) and 0 < duration <= 241_000_000_000, "duration")
    out = text(path / (tag + ".stdout"))
    require(not text(path / (tag + ".stderr")), "unexpected diagnostics")
    same(report, dict(cmd, code=0, elapsedNs=duration, stderr=sha256(b"").hexdigest(),
                      stdout=sha256(out.encode()).hexdigest()), "different command or output " + tag)
    times[logs + "/" + tag] = duration
    if logs == "export":
        same(report["stdout"], EXPORT[tag], "unreviewed export message")
    return out


def buffer(case, arm, actual, proposals):
    """Undo the certificate substitution and compare the entire warm source."""
    header = "".join(f"-- {p.name} SHA256 {digest(p)}\n" for p in sorted(proposals))
    require(actual.startswith(header), "proposal identities")
    body = actual[len(header):]
    body = src.snapshots.once(body, "import Rank" + case.name, "import Reuse" + case.name)
    if arm != "subproof":
        body = src.snapshots.once(body, "refine ⟨fixed _ _,rfl,rfl,rfl,oldRanking a,",
                                  "refine ⟨fixed _ _,rfl,rfl,rfl,rfl,")
    expected = (src.version(case.name, "original") if arm == "original" else
                "import EditInputs\n" + src.observer.source(case.name, arm))
    same(body, expected, "different warm source")


def rank(case, rows):
    """Follow the application edge. An unused constant is insufficient."""
    names = {}
    for i, (tag, *args) in enumerate(rows):
        if tag == "anon":
            names[i] = ""
        if tag in ("str", "num"):
            names[i] = (names[args[0]] + "." + str(args[1])).lstrip(".")
    node = rows[-1][3]
    fields = []
    for _ in range(12):
        app, node, arg = rows[node]
        require(app == "app", "constructor spine")
        fields.insert(0, arg)
    same([rows[node][0], names.get(rows[node][1])],
         ["const", "Theseus.Framework.Revalidate.Plan.Checked.mk"], "not a checked plan")
    app, fn, binder = rows[fields[9]]
    same([app, rows[fn][0], names.get(rows[fn][1]), rows[binder]],
         ["app", "const", case.namespace + ".oldRanking", ["bvar", 0]], "wrong winner proof")


def review(root):
    root = canonical(root)
    shared, prior = root / "support", root / "original" / src.LIB
    nodes, getters = root / "nodes", root / "getters"
    support_id = support(root, prior)
    times, objects, sources = {}, {}, {}

    def unit(logs, mod, cwd, search):
        obj, source = cwd / (mod + ".olean"), cwd / (mod + ".lean")
        sources[logs + "/" + mod] = digest(source)
        objects[logs + "/" + mod] = digest(obj)
        with obj.open("rb") as f:
            require(f.read(14) == b"olean\x04\x014.37.1\0", "object format")
        return command(root, times, logs, mod, cwd, FLAGS + ["-R", cwd, "-o", obj, source], search)

    def export(label, script, expected, **env):
        same(text(script), expected, "different export source")
        return command(root, times, "export", label, script.parent, FLAGS + [script], prior, **env)

    get = export("getters", getters / "ExportGetter.lean", text(HERE / "ExportGetter.lean"))
    results = {a: {} for a in ARMS}
    files = {a: set() for a in ARMS}
    for case, report in zip(CASES, map(parse, get.splitlines()), strict=True):
        cert, mod, stem = "Rank" + case.name, "Measured" + case.name, case.name.lower()
        same(text(shared / (cert + ".lean")), text(RANKED / (cert + ".lean")), "certificate source")
        assumptions = observer.r.axioms(case)
        same(unit("certs", cert, shared, shared).splitlines(),
             [assumptions[0].replace(".exchanged", ".oldRanking")], "certificate assumptions")
        buffer(case, "original", text(prior / (mod + ".lean")), [])
        trace, *axioms = unit("before", mod, prior, prior).splitlines()
        same(axioms, assumptions, "prior assumptions")
        same(parse(trace), dict(schema="theseus.choices/1", ordinals=case.ordinals,
                                attempts=case.rules * len(case.ordinals)), "prior resolution")
        node = parse(export(case.name, nodes / ("Export" + case.name + ".lean"),
                            src.exporter(case.name), THESEUS_ORIGINAL=stem))
        getter = getters / ("getter" + case.side + ".dag.json")
        dag, tape = nodes / (stem + ".dag.json"), nodes / (stem + ".json")
        for payload, entry, goal in zip([dag, getter], [node, report], case.roots(), strict=True):
            same(digest(payload), PROOFS[payload.name], "different exported proof")
            same([entry["bytes"], entry["owner"], entry["parent"]],
                 [payload.stat().st_size, mod, goal], "export identity")
        same(text(tape), text(SRC / tape.name), "different tape")
        tag, rows = read(dag)
        same(tag, "theseus.expr.1", "DAG format")
        same(observer.r.direct_names(rows), node["direct"], "proof dependencies")
        rank(case, rows)
        for arm in ARMS:
            dest = root / arm
            proposals = [getter] if arm == "declaration" else [getter, dag, tape]
            for p in proposals:
                same(text(dest / p.name), text(p), "different consumer data")
            buffer(case, arm, text(dest / (mod + ".lean")), proposals)
            files[arm].update([mod + ".lean", mod + ".olean", *(p.name for p in proposals)])
            log = unit(arm + "-logs", mod, dest, shared)
            results[arm][case.name] = observer.commands(log, case, arm)

    require(len(set(objects.values())) == len(objects), "repeated module")
    for arm in ARMS:
        inventory(root / arm, files[arm])
        same(read(root / (arm + ".json")), results[arm], "incorrect totals or commands")
    receipts = {k: digest(root / (k + ".status")) for k in times}

    def summary(row):
        return dict(visits=row["candidates"], totals=row["costs"], parent=row["commands"][0]["costs"],
                    getter=row["commands"][1]["costs"])
    cases = {}
    for case in CASES:
        a, b = (summary(results[arm][case.name]) for arm in ARMS)
        delta = {k: {c: a[k][c] - b[k][c] for c in COSTS} for k in ("totals", "parent", "getter")}
        cases[case.name] = dict(declaration=a, subproof=b, declarationMinusSubproof=delta)
    return dict(schema="theseus.ranked.commands/1", acceptance=False, cases=cases, elapsedNs=times,
                support=support_id, sources=sources, objects=objects, data=PROOFS, receipts=receipts)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    cli.add_argument("--against", type=Path)
    args = cli.parse_args()
    result = review(args.work)
    if args.against:
        same(result, read(args.against), "different retained report")
    print(json.dumps(result, indent=2, sort_keys=True))
