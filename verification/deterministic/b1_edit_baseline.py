"""Generate and verify the in-trial support and the original ranked Lake parents."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
try:
    import b1_edit as reducer
    import b1_edit_arm as arm
    from b1_edit_arm import ROOT, LIB, t, bound, edits, need, key, same, digest, tree, load
finally:
    sys.path.pop(0)

pair = edits.pair
SELF = "verification/deterministic/b1_edit_baseline.py"
SCHEMA = "theseus.b1-edit-preparation/1"
TEST = Path("tests/framework")
NATIVE = ("A", "B", "AB", "BA", "EditA", "EditB")
GROUPS = [
    ("", "AccumulatorPublic Accumulator OwnerDestroy Shift"),
    ("edits", "Compare Count Reset Replace ReuseCount ReuseReset Observers"),
    ("choice", "CommandCost Measured MeasuredRecall"),
    ("observation", "GetterData"),
    ("receipts", "ReceiptProfiles"),
    ("ranked", "RankCount RankReset ModuleCost"),
]
TOP = ["GetterData", "Observers", "ModuleCost", "RankCount", "RankReset", "BoundCount", "BoundReset"]
UMBRELLA = "TrialImports"
FLAGS = ["lean", "-j1", "-DElab.async=false"]
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def scope(run, request, mode):
    same(request, arm.request(*(request[f] for f in ("row", "case", "trial", "output", "arm"))),
         "noncanonical role")
    _, origin, baseline = arm.paths(run, request)
    if mode == "baseline":
        need(request["owner"] == request["key"], "only the first slot owns the baseline")
        return baseline
    need(mode == "clean" and request["arm"] == "clean", "wrong clean slot")
    return origin


def modes(r):
    """Only new preparation work owned by this slot, before the arm command."""
    return (["baseline"] if r["owner"] == r["key"] else []) + (["clean"] if r["arm"] == "clean" else [])


def sources():
    base = "verification/deterministic/"
    paths = {SELF, "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "scripts/ReplayInventory.lean", base + "warm/ExportGetter.lean"}
    for group, stems in [
        ("", "b1_edit b1_edit_lake b1_edit_arm b1_edit_support"),
        ("warm", "bound whole check_whole check_ranked buildlog metrics ranked trial sources jobcost"),
        ("pair", "generate edits"), ("editor", "snapshots lsp"), ("maintenance", "envelope"),
        ("choice", "check check_observer retained probe observer reopen")]:
        paths.update(str(Path(base) / group / (m + ".py")) for m in stems.split())
    for group, names in [*GROUPS, ("proofdata-export", "Export"), ("observation", "OldGetter"),
                         ("edits", "BindingRead BindingCount BindingReset"),
                         ("receipts", "ReceiptCount ReceiptReset")]:
        paths.update(str(TEST / group / (mod + ".lean")) for mod in names.split())
    paths.update(str(TEST / "receipts" / f) for f in ["count.json", "reset.json"])
    for name in ["A", "B", "AB", "BA"]:
        paths.update(pair.UNITS[name].sources())
    return sorted(paths)


def bind(run, src, slot):
    """Use one existing reservation. This wrapper owns the whole slot including its preparations."""
    job = arm.bind(run, src, slot)
    for name in sources():
        same(digest(ROOT / name), src["files"][name]["sha256"], "unreviewed input " + name)
    same(job["argv"][2:4], [arm.SELF, "run"], "expected arm route")
    job["argv"][2:4] = [SELF, "slot"]
    return job


def prerequisites():
    """Only the ordinary pinned build. There is no path input for a previous proof tree."""
    env = arm.environment()
    tools = Path(env["PATH"].split(":")[0])
    manifest = bound.reader.read(ROOT / "lake-manifest.json")
    packages = {p["name"]: p["subDir"] for p in manifest["packages"]}
    same(packages, {"iris": "Iris", "batteries": None, "Qq": None}, "Lake dependency names")
    need(len(manifest["packages"]) == len(packages), "duplicate Lake package")
    roots = {"Theseus": ROOT / LIB}
    for name, namespace in [("batteries", "Batteries"), ("Qq", "Qq"), ("iris", "Iris")]:
        roots[namespace] = ROOT / ".lake/packages" / name / (packages[name] or "") / LIB
    roots["system"] = tools.parent / "lib/lean"
    need(all(p.is_dir() and p.resolve(strict=True) == p for p in roots.values()), "indirect dependency")
    inputs = [ROOT / name for name in sources()]
    inputs.extend([ROOT / pair.BIN, *(tools / f for f in ["lean", "leanchecker", "lake"])])
    return roots, {str(p): digest(p) for p in inputs}


def flat_sources():
    files = {mod + ".lean": (ROOT / TEST / group / (mod + ".lean")).read_bytes()
             for group, mods in GROUPS for mod in mods.split()}
    files.update(bound.laws())
    names = {Path(p).stem for p in files} | set(NATIVE)
    same(sorted(names), sorted((bound.ranked.COMMON - {"EditInputs", "Qq"}) | arm.EXTRAS),
         "local dependency coverage")
    files[UMBRELLA + ".lean"] = "".join("import " + m + "\n" for m in TOP).encode()
    return files


class Session:
    """Execution and reconstruction share the recipe. Reading never submits an argv."""
    def __init__(self, folder, writing):
        self.out, self.writing = folder, writing
        self.logs = folder / "logs"
        self.records, self.stages, self.expected = [], [], set()
        if writing:
            folder.mkdir()
        need(folder.is_dir() and folder.resolve(strict=True) == folder, "preparation directory")

    def file(self, path, data=None):
        if isinstance(data, str):
            data = data.encode()
        if data is not None and self.writing:
            t.write(path, data)
        identity = digest(path)
        if data is not None:
            need(sha256(data).hexdigest() == identity, "changed " + path.name)
        self.expected.add(str(path.relative_to(self.out)))
        return identity

    def job(self, tag, phase, cwd, args, **env):
        args = list(map(str, args))
        if self.writing:
            t.job(self.logs, tag, cwd, args, **env)
        stem = self.logs / tag
        paths = {suffix: stem.with_suffix("." + suffix) for suffix in ("cmd", "status", "stdout", "stderr")}
        hashes = {k: self.file(p) for k,p in paths.items()}
        raw = load(paths["status"])
        cmd, status = t.jobcost.successful(load(paths["cmd"]), raw, measured=True)
        expected = dict(cwd=str(cwd), args=args, timeout=240, env=arm.environment() | env)
        same(cmd, expected, "command " + tag)
        same(status, dict(expected, elapsedNs=raw["elapsedNs"], code=0, stdout=hashes["stdout"],
                          stderr=hashes["stderr"]), "status " + tag)
        out, err = paths["stdout"].read_text(), paths["stderr"].read_text()
        need(not err or phase == "setup", "diagnostic " + tag)
        self.records.append(raw)
        self.stages.append(dict(name=tag, phase=phase, receipt=hashes["status"], usage=raw["usage"]))
        return out


def native(s, search):
    """Copy only the public unit closure. Apply the two pinned edits under stable labels."""
    originals = {}
    for name in NATIVE:
        changed = name.startswith("Edit")
        stem = name.removeprefix("Edit")
        unit = pair.UNITS[stem]
        cwd = s.out / "inputs" / name
        s.file(cwd / "lean-toolchain", (ROOT / "lean-toolchain").read_bytes())
        s.file(cwd / "lakefile.toml", 'name = "editedInputs"\n')
        sources = {}
        for rel in unit.sources():
            data = (ROOT / rel).read_bytes()
            if changed:
                file, old, new = edits.EDITS[stem]
                if rel == str(pair.SRC / file):
                    need(data.count(old) == 1, "edit location")
                    data = data.replace(old, new)
            sources[rel] = s.file(cwd / rel, data)
        module = s.out / "source" / (name + ".lean")
        if s.writing:
            module.parent.mkdir(exist_ok=True)
        argv = unit.command(module)
        argv[0] = str(ROOT / pair.BIN)
        symbol = "Pair.edit" + stem if changed else unit.name
        argv[argv.index("--name")+1] = symbol
        s.job("write-" + name, "translation", cwd, [*argv, "--write"], LEAN_PATH=search, CLANGXX="clang++-22")
        pin = s.file(module)
        s.job("read-" + name, "translation", cwd, argv, LEAN_PATH=search, CLANGXX="clang++-22")
        same(s.file(module), pin, "native readback")
        manifest = cwd / "lake-manifest.json"
        if manifest.exists():
            s.file(manifest)
            same(bound.reader.read(manifest)["packages"], [], "unexpected native dependencies")
        code = module.read_text()
        need(code.count(f"def {symbol} : Theseus.Program :=\n") == 1 and
             code.count(f"def {symbol}_declarations :") == 1, "native declaration " + name)
        same(re.findall(r"^-- (examples/\S+) SHA256 ([0-9a-f]{64})$", code, re.M),
             list(sources.items()), "native provenance")
        if not changed:
            originals[name] = code
            continue
        before = originals[stem]
        for title in ("Flags", "Declarations SHA256"):
            pattern = rf"^-- {title} (.+)$"
            actual = re.findall(pattern, code, re.M)
            need(len(actual) == 1 and actual == re.findall(pattern, before, re.M), "translation options")
        changes = [i for i,(a,b) in enumerate(zip(edits.functions(before), edits.functions(code), strict=True))
                   if a != b]
        same(changes, [9,10,11,12] if stem == "A" else [4], "edited functions")
        ids = lambda c: set(re.findall(r'\bid := "(d[0-9]+)"', c))
        need(ids(before) <= ids(code), "missing original declaration")
        same(sorted(ids(code) - ids(before)), [] if stem == "A" else ["d5"], "new declaration")


def closure(s, roots, modules, text):
    """Keep only the newly compiled flat files, project libraries and named dependencies."""
    library, inventory, seen = s.out / "original" / LIB, {}, set()
    for line in text.splitlines():
        mod, filename = line.split("\t")
        need(re.fullmatch(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*", mod)
             and mod not in seen and mod not in t.BLOCKED, "unexpected closure name")
        seen.add(mod)
        path = Path(filename)
        rel = mod.replace(".", "/")
        if mod in modules:
            base, origin = s.out / "objects", "local"
        else:
            origin = mod.partition(".")[0]
            if origin not in roots or origin == "system":
                origin = "system"
            base = roots[origin]
        expected = base / (rel + ".olean")
        need(path == expected and path.resolve(strict=True) == expected, "shadowed " + mod)
        if origin == "system" or mod == UMBRELLA:
            continue
        for suffix in SUFFIXES:
            part = base / (rel + suffix)
            if part.exists():
                name = rel + suffix
                # Stable provenance labels keep EditInputs identical across equivalent copies.
                content = s.file(library / name, part.read_bytes())
                same(digest(part), content, "different staged object")
                inventory[name] = dict(path=origin + "/" + name, sha256=content)
    need("Init" in seen and modules <= seen, "short closure")
    return inventory


def prepare(s, roots):
    files = flat_sources()
    names = [*NATIVE, *(Path(f).stem for f in files)]
    need(len(set(names)) == len(names), "duplicate module")
    src, objs = s.out / "source", s.out / "objects"
    if s.writing:
        objs.mkdir()
    search = os.pathsep.join(str(p) for p in roots.values())
    native(s, search)
    for leaf, data in files.items():
        s.file(src / leaf, data)
    lean_path = os.pathsep.join([str(objs), search])
    for mod in names:
        obj = objs / (mod + ".olean")
        log = s.job("build-" + mod, "support", src,
                    [*FLAGS, "-R", ".", "-o", obj, mod + ".lean"], LEAN_PATH=lean_path)
        need(not any(t in log for t in ("sorryAx", "warning:", "error:")), "support diagnostics " + mod)
        s.file(obj)
        for suffix in SUFFIXES[1:]:
            companion = objs / (mod + suffix)
            if companion.exists():
                s.file(companion)
    output = s.job("closure", "dependency", src, ["lean", "-j1", "--run", t.INSPECT, "--closure", UMBRELLA],
                   LEAN_PATH=lean_path)
    pins = closure(s, roots, set(names), output)
    original = s.out / "original"
    s.file(s.out / "prepare/support.json", t.encode(pins))
    s.file(original / "EditInputs.lean", t.inputs(pins))
    s.file(original / "lakefile.toml", bound.src.TOML)
    s.file(original / "lean-toolchain", (ROOT / "lean-toolchain").read_bytes())
    replay(s, "support-replay", original, names[:-1])
    return pins


def replay(s, label, folder, modules):
    output = s.job(label, "replay", folder, ["leanchecker", "-v", *modules], LEAN_PATH=str(folder / LIB))
    same(sorted(output.splitlines()), sorted("replaying " + m for m in modules), "replay " + label)


def prior_build(root, mod, stdout):
    """Check the Lake setup and the exact source and import paths of the newly built dependency."""
    lake = arm._warm[1]
    lean = Path(arm.environment()["PATH"].split(":")[0]) / "lean"
    dep = arm.lake.compile_command(lake, root, lean, "EditInputs")
    command = arm.lake.compile_command(lake, root, lean, mod)
    rebuilt = arm.lake.cold_trace(lake, bound.reader, root, mod, command)
    if mod == "EditInputs":
        arm.lake.cold_job(stdout, dep)
    else:
        arm.lake.measured_job(stdout, mod, dep, rebuilt)
        need(len(rebuilt) == 4 and all(line.startswith("info: " + mod + ".lean:") for line in rebuilt[1:]),
             "prior diagnostics")


def old(s):
    """The proposals must be exported from this Lake library, never supplied by a prior trial."""
    root, nodes, getters = (s.out / p for p in ("original", "nodes", "getters"))
    search = str(root / LIB)
    for mod in ["EditInputs", *t.NAMES]:
        dependency = mod == "EditInputs"
        if not dependency:
            s.file(root / (mod + ".lean"), bound.ranked.parent(mod.removeprefix("Measured"), "original"))
        stdout = s.job(mod, "setup" if dependency else "parent", root,
                       ["lake", "-v", "build", "+" + mod + ":olean"])
        arm.outcome(mod, mod, stdout, "")
        prior_build(root, mod, stdout)
        for name in arm.artifacts(mod):
            s.file(root / name)
        if not dependency:
            case, = [c for c in bound.CASES if mod == "Measured" + c.name]
            trace, = [line for line in stdout.splitlines() if "theseus.choices/1" in line]
            same(bound.reader.parse(trace[trace.index("{"):]),
                 dict(schema="theseus.choices/1", ordinals=case.ordinals,
                      attempts=case.rules * len(case.ordinals)), "prior search")
            assumptions = [line[line.index("'"):] for line in stdout.splitlines()
                           if "depends on axioms:" in line]
            same(assumptions, [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                               for name in case.roots()], "prior proofs")
    if (root / "lake-manifest.json").exists():
        s.file(root / "lake-manifest.json")
    replay(s, "parent-replay", root, ["EditInputs", *t.NAMES])
    prior = bound.w.prior
    results = {}
    for case in bound.CASES:
        stem = case.name.lower()
        script = nodes / ("Export" + case.name + ".lean")
        s.file(script, t.src.exporter(case.name))
        raw = s.job("export-" + case.name, "export", nodes, [*FLAGS, script],
                    LEAN_PATH=search, THESEUS_ORIGINAL=stem)
        same(sha256(raw.encode()).hexdigest(), prior.EXPORT[case.name], "node export")
        report = bound.reader.parse(raw)
        node = nodes / (stem + ".dag.json")
        tape = nodes / (stem + ".json")
        same(s.file(tape), digest(t.src.SRC / tape.name), "resolution tape")
        same(s.file(node), prior.PROOFS[node.name], "node identity")
        same([report["owner"], report["parent"], report["source"]["consumerArgument"],
              report["bytes"], report["rejectedControls"]],
             ["Measured" + case.name, case.roots()[0], 8, node.stat().st_size,
              ["ambiguous", "extra binder", "detached"]], "local use")
        need(case.namespace + ".oldRanking" in report["direct"], "prior ranking")
        tag, rows = bound.reader.read(node)
        same(tag, "theseus.expr.1", "proposal format")
        prior.rank(case, rows)
        results[case.name] = dict(node=digest(node), tape=digest(tape), local=report["source"])
    script = getters / "ExportGetter.lean"
    s.file(script, (t.HERE / script.name).read_bytes())
    raw = s.job("export-getters", "export", getters, [*FLAGS, script], LEAN_PATH=search)
    same(sha256(raw.encode()).hexdigest(), prior.EXPORT["getters"], "getter export")
    for case, report in zip(bound.CASES, map(bound.reader.parse, raw.splitlines()), strict=True):
        path = getters / ("getter" + case.side + ".dag.json")
        same(s.file(path), prior.PROOFS[path.name], "getter identity")
        same([report[k] for k in ("owner", "parent", "file", "bytes", "kernelChecked", "rejectedDetached")],
             ["Measured" + case.name, case.roots()[1], path.name, path.stat().st_size, True, True],
             "independent getter")
        results[case.name].update(getter=digest(path), declaration=report["parent"])
    return results


def process(root, request, mode, *, writing=False):
    folder = scope(root, request, mode)
    need(folder.parent.resolve(strict=True) == folder.parent, "slot directory")
    s = Session(folder, writing)
    clock = folder / "clock.json"
    clocks = dict(startNs=monotonic_ns()) if writing else load(clock)
    roots, prerequisites_before = prerequisites()
    pins = prepare(s, roots)
    proposals = old(s) if mode == "baseline" else {}
    files, inventory = arm.seed(folder, mode == "clean")
    same(inventory, pins, "staged support")
    same(prerequisites()[1], prerequisites_before, "input drift")
    t.jobcost.serial(s.records)
    if writing:
        clocks["endNs"] = monotonic_ns()
        t.write(clock, t.encode(clocks))
    need(clocks.keys() == {"startNs","endNs"} and all(type(x) is int for x in clocks.values()) and
         0 < clocks["startNs"] <= s.stages[0]["usage"]["startNs"]
         < s.stages[-1]["usage"]["endNs"] <= clocks["endNs"], "stage interval")
    s.file(clock)
    report = folder / "report.json"
    actual = tree(folder)
    if not writing:
        actual.pop("report.json")
    need(actual.keys() == s.expected, "preparation inventory")
    result = dict(schema=SCHEMA, mode=mode, role=request, scope="current-group-preparation",
                  inputs=prerequisites_before, tree=key(actual), seed=key(files), stages=s.stages,
                  support=key({n: item["sha256"] for n, item in pins.items()}),
                  clock=clocks, exports=proposals, acceptance=False)
    if writing:
        t.write(report, t.encode(result))
    else:
        same(load(report), result, "changed preparation")
    return result


def verify(root, r, mode, pin):
    """One call per preparation under supervisor control."""
    file = scope(root, r, mode) / "report.json"
    same(digest(file), pin, "preparation pin")
    result = process(root, r, mode)
    same(digest(file), pin, "preparation changed during verification")
    return result


def consume(owner, observation, baseline, clean=None):
    """Use outputs of verify and arm.checked_observation directly. Do not parse untrusted summaries."""
    same(observation["role"], key(owner), "wrong measured arm")
    prior = baseline["role"]
    same([baseline["schema"], baseline["mode"], prior["key"], prior["owner"]],
         [SCHEMA, "baseline", owner["owner"], owner["owner"]], "baseline group")
    same([prior[k] for k in ("row","case","trial","output","ownerDirectory")],
         [owner[k] for k in ("row","case","trial","output","ownerDirectory")], "group identity")
    same(observation["support"], baseline["support"], "support mismatch")
    need((clean is not None) == (owner["arm"] == "clean"), "clean preparation requirement")
    ready = baseline["clock"]["endNs"]
    if clean is None:
        same(observation["before"], baseline["seed"], "warm seed")
    else:
        same([clean["schema"],clean["mode"],clean["role"]["key"],clean["exports"],clean["support"]],
             [SCHEMA,"clean",owner["key"],{},baseline["support"]], "clean group")
        need(ready <= clean["clock"]["startNs"], "clean before baseline")
        ready = clean["clock"]["endNs"]
    need(ready <= observation["clock"]["startNs"], "early arm")
    return observation


def receipt(root, r):
    package, _, prior = arm.paths(root, r)
    folder = package.parent
    names = {"arm", *modes(r)}
    need(folder.resolve(strict=True) == folder and
         sorted(p.name for p in folder.iterdir()) == sorted(names), "slot inventory")
    return dict(schema="theseus.b1-edit-slot/1", role=r, baseline=digest(prior / "report.json"),
                records={n: digest(folder / n / "report.json") for n in sorted(names)})


def run(root, r):
    """Fail without reusing a partial output. The supervisor pins the returned stdout."""
    same(r, arm.request(*(r[f] for f in ("row", "case", "trial", "output", "arm"))), "arm request")
    folder, _, prior = arm.paths(root, r)
    folder.parent.mkdir()
    for mode in modes(r):
        process(root, r, mode, writing=True)
    baseline = digest(prior / "report.json")
    arm.run(root, r)
    result = receipt(root, r)
    same(result["baseline"], baseline, "baseline changed during the arm")
    return result


def checked_observation(root, src, slot, owner, stdout_pin, baseline_pin=None):
    """Use only released roles and a trusted digest of the whole slot's stdout.
    On following arms supply the baseline digest already checked on the first arm.
    """
    r = arm.request(*(slot[k] for k in ("row", "case", "trial", "output", "arm")))
    same({k: owner[k] for k in r}, r, "slot owner")
    same(owner["command"], key(bind(root, src, slot)), "reviewed preparation route")
    rec = receipt(root, r)
    same(sha256(t.encode(rec)).hexdigest(), stdout_pin, "supervisor receipt")
    owner_arm = r["key"] == r["owner"]
    need((baseline_pin is None) == owner_arm, "missing or repeated baseline owner")
    same(rec["baseline"], rec["records"]["baseline"] if owner_arm else baseline_pin,
         "different baseline")
    arms = arm.ARMS[r["row"]]
    prior = arm.request(r["row"], r["case"], r["trial"], r["output"],
                        arms[0] if r["trial"] % 2 else arms[-1])
    baseline = verify(root, prior, "baseline", rec["baseline"])
    clean = verify(root, r, "clean", rec["records"]["clean"]) if r["arm"] == "clean" else None
    result = arm.check(root, r)
    same(receipt(root, r), rec, "slot changed under verification")
    prep = [p for p in (baseline if owner_arm else None, clean) if p is not None]
    obs = dict(result["measurement"], role=key(owner), clock=result["clock"], support=result["support"],
               stages=result["stages"], report=rec["records"]["arm"], supervisor=stdout_pin,
               baseline=rec["baseline"], preparation=prep)
    return consume(owner, obs, baseline, clean)


def reduce_series(roles, observations):
    """Enforce serial ownership and retain the separate preparation ledger."""
    charges, owners, end = [], {}, 0
    for r, obs in zip(roles, observations, strict=True):
        same([p["mode"] for p in obs["preparation"]], modes(r), "wrong preparation accounting")
        if r["key"] == r["owner"]:
            need(r["owner"] not in owners and obs["baseline"] not in owners.values(), "reused baseline")
            owners[r["owner"]] = obs["baseline"]
        same(obs["baseline"], owners[r["owner"]], "baseline reassignment")
        for p in obs["preparation"]:
            need(end <= p["clock"]["startNs"], "preparation overlap")
            end = p["clock"]["endNs"]
        need(end <= obs["clock"]["startNs"], "arm overlap")
        end = obs["clock"]["endNs"]
        charges.append(dict(key=r["key"], baseline=obs["baseline"], supervisor=obs["supervisor"],
                            preparation=obs["preparation"], armStages=obs["stages"], clock=obs["clock"]))
    counters = reducer.reduce_series(roles, observations)
    return dict(scope="preparation-and-single-arm", counters=counters, ledger=charges,
                baselines=len(owners), acceptance=False)


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == ROOT
         and Path(__file__).absolute() == ROOT / SELF, "use python3 -IB from project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("action", choices=["slot"])
    parser.add_argument("root", type=Path)
    parser.add_argument("row", choices=list(arm.ARMS))
    parser.add_argument("case", choices=list(arm.CASES))
    parser.add_argument("trial", type=int, choices=arm.TRIALS)
    parser.add_argument("output", choices=arm.PASSES)
    parser.add_argument("arm", choices=list(arm.MODE))
    opts = parser.parse_args()
    r = arm.request(opts.row, opts.case, opts.trial, opts.output, opts.arm)
    need(all(os.environ.get(k) == v for k, v in arm.environment().items()), "job environment")
    sys.stdout.buffer.write(t.encode(run(opts.root, r)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, IndexError, OSError, AttributeError, RecursionError) as exc:
        sys.exit(f"preparation rejected: {exc}")
