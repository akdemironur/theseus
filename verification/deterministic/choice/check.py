"""Read the four public choice probes without importing or running probe.py.

Usage: python3 -I -B verification/deterministic/choice/check.py EVIDENCE/choices-03
Retain stdout outside the probe directory. An optional --against REPORT compares
all checked values and artifact hashes with a previously retained report.
"""
import argparse
from dataclasses import dataclass
from decimal import Decimal
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CHOICE = ROOT / "tests/framework/choice"
SRC = ROOT / "tests/framework/receipts"
TOOLS = [HERE / "probe.py", CHOICE / "Measured.lean", CHOICE / "CommandCost.lean"]
ARMS = ("resolve", "reuse")
STAGES = ("consumer", "audit", "replay")
PHASES = ("setup", "dependency", "search", "replay", "validation", "checking")
COSTS = (*PHASES, "raw", "elaboration")


@dataclass(frozen=True)
class Case:
    name: str
    side: str
    namespace: str
    rules: tuple
    ordinals: tuple
    helpers: int
    # Reviewed audit templates commit to the full typed statements, positive
    # dependencies, banned parents and prior-provider import checks.
    audit_sha: str

    def roots(self):
        return [self.namespace + ".exchanged", "Observers.retained" + self.side]

    def decision(self, arm):
        lower = self.name.lower()
        if arm == "reuse":
            return f'load_file% "{lower}.json"'
        policy = "policy" if self.side == "A" else "cfg"
        return f"resolve_file% ReceiptCases.{lower} {policy} plan"


CASES = (
    Case("Count", "A", "Count.Replay", ("Count.Cursor.test", "Count.Readable.compare",
         "Count.Cursor.advance"), (1, 2), 0,
         "8983e21500826c21ee30b4f0b78e3f32d9d7d499e366ddfc5d19e8178d166436"),
    Case("Reset", "B", "OwnerReset.Replay", ("OwnerReset.Replace.dropSaved", "OwnerReset.Nested.enter"),
         (1,), 5, "e4779eeaf92d42598d037524caea819578e0a7996ff3757371a47fc4050cebf6"),
)


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def same(actual, expected, problem):
    def encode(x):
        return json.dumps(x, sort_keys=True, allow_nan=False)
    require(encode(actual) == encode(expected), problem)


def canonical(path):
    p = Path(path).absolute()
    require(p.resolve(strict=True) == p, f"indirect input {path}")
    return p


def regular(path):
    require(canonical(path).is_file(), f"unexpected file type {path}")
    return path


def text(path):
    return regular(path).read_bytes().decode("utf-8")


def digest(path):
    return sha256(regular(path).read_bytes()).hexdigest()


def parse(s):
    def unique(items):
        require(len(dict(items)) == len(items), "duplicate JSON field")
        return dict(items)
    data = json.loads(s, object_pairs_hook=unique)
    json.dumps(data, allow_nan=False)
    return data


def read(path):
    return parse(text(path))


def nat(n):
    return type(n) is int and n >= 0


def inventory(folder, files):
    same(sorted(p.name for p in canonical(folder).iterdir()), sorted(files), "unexpected probe inventory")
    return {s: digest(folder / s) for s in sorted(files)}


def signature(path, expected):
    lines = [digest(p) + "  " + str(p.relative_to(ROOT) if p.is_relative_to(ROOT) else p)
             for p in expected]
    same(text(path), "".join(line + "\n" for line in lines), f"source pins {path.name}")


def environment(folder, prefix, lean_path=None):
    e = folder.parent
    lake = [*(ROOT / ".lake/packages" / n / ".lake/build/lib/lean" for n in ("Qq", "batteries", "iris/Iris")),
            ROOT / ".lake/build/lib/lean", prefix / "lib/lean"]
    if lean_path is None:
        roots = [*lake, folder, e / "choice-cost-01/v2", e / "maintenance-01/fresh-02/objects",
                 e / "reuse-01/check-03/objects", e / "receipt-01", e / "master-01/pair-01/objects"]
    else:
        # Use an independently supplied complete consumer path, never trust
        # the environment field inside a probe log to select its own inputs.
        roots = [Path(s) for s in lean_path.split(os.pathsep)]
        require(len(roots) > len(lake) and roots[:len(lake)] == lake, "expected Lake roots then support")
        require(os.pathsep.join(map(str, roots)) == lean_path, "noncanonical search path")
    require(len(set(roots)) == len(roots) and all(p.is_absolute() and p.is_dir() for p in roots),
            "search roots must be absolute distinct directories")
    return list(map(canonical, roots))


def inputs(paths, case, external=False):
    # Bind first-hit module resolution to the actual pilot roots. Two support
    # files have additional search hits. Require byte equality on those copies.
    approved = {"Measured": [5], "CommandCost": [6], "ReceiptProfiles": [7, 9],
                "Reuse" + case.name: [8], "Observers": [8], "Theseus.Framework.ChoiceTrace": [3],
                "Theseus.Framework.ChoiceMode": [3], "Theseus.Framework.ReceiptFile": [3],
                "tests.framework.AuditParts": [9, 10], "Measured" + case.name: [], "Check" + case.name: []}
    pinned = [TOOLS[0], SRC / f"Receipt{case.name}.lean", SRC / (case.name.lower() + ".json"),
              ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    observed = {}
    for module, places in approved.items():
        obj = module.replace(".", "/") + ".olean"
        actual = [i for i, p in enumerate(paths) if os.path.lexists(p / obj)]
        if external and places and places[0] >= 5:
            require(actual and actual[0] >= 5, "unexpected support location " + module)
            places = actual
        same(actual, places, "module shadowing " + module)
        if not places:
            continue
        hits = [paths[i] / obj for i in places]
        if len(hits) > 1:
            require(len({digest(p) for p in hits}) == 1, "changed shadow copy")
        observed[module] = {str(p): digest(p) for p in hits}
        if module not in ("Theseus.Framework.ReceiptFile", "tests.framework.AuditParts"):
            pinned.append(hits[0])
    return {str(p): digest(p) for p in pinned}, observed


def sources(folder, case, arm):
    # Check the exact original prefix, parent and observer proofs. Recover the
    # original statement from the measured one, independent of the generator.
    measured = text(folder / f"Measured{case.name}.lean")
    template = text(SRC / f"Receipt{case.name}.lean")
    lower = case.name.lower()
    head, original = template.split("def external := ", 1)
    _, original = original.split("theorem exchanged ")
    arg, ty = ("ready", "Ready") if case.side == "A" else ("support", "inputs")
    prefix = f"cost_theorem exchanged : ∀ (a : Args), {ty} a →"
    actual, tail = measured.split(prefix)
    same(actual, "import Measured\n" + head.rstrip() + "\n\n", "consumer imports and prefix")
    decision = case.decision(arm)
    block = (f"  intro a {arg}\n  let external : File := {decision}\n"
             f"  have accepted : Plan.Accepted ReceiptCases.{lower} (prior a) external :=\n"
             "    validate% (by exact ⟨by decide,rfl,⟨rfl⟩⟩)\n")
    statement, proof = tail.split(block)
    tape = str(list(case.ordinals))
    require(statement.count(tape) == 1 and proof.startswith("  have old :") and
            proof.count("old.exchange current accepted") == 1, "typed exchange boundary")
    restored = (f"(a : Args) ({arg} : {ty} a) :" + statement.replace(tape, "external.ordinals")
                + proof.replace("old.exchange current accepted", "old.exchange current (accepted a)")
                       .replace("cost_theorem retained", "theorem retained"))
    same(restored, original, "changed parent or observer proof")
    same(digest(folder / f"Check{case.name}.lean"), case.audit_sha, "changed application audit")
    receipt = lower + ".json"
    if arm == "reuse":
        same(text(folder / receipt), text(SRC / receipt), "stale receipt")
    data = read(SRC / receipt)
    same([data["version"], data["ordinals"], data["profile"]["inputs"]],
         [1, case.ordinals, "annotated"], "receipt version or ordinals")
    same(data["profile"]["applications"][:len(case.ordinals)],
         [case.rules[i] for i in case.ordinals], "receipt selections")
    return measured.replace(decision, "<decision>")


def spans(raw, root, action, helpers):
    """Disjoint siblings for these *specific* two commands.

    Check the trace's completion order separately from chronological order:
    inner Kernel nodes are collected after the term actions return. These
    fixtures have no nested marked alternatives or failed attempts. A new
    shape needs separate review instead of silently counting a nested span.
    """
    fields = ["schema", "name", "ok", "split", "start", "stop", "kernelLabels", "intervals", *COSTS]
    same(sorted(raw), sorted(fields), "command schema")
    same([raw["schema"], raw["name"], raw["ok"], raw["split"]],
         ["theseus.command-cost/2", root, True, True], "failed, swapped or inseparable root")
    require(nat(raw["start"]) and nat(raw["stop"]) and raw["stop"] < 2**53, "invalid heartbeat endpoint")
    labels = [f"{root}._proof_{i}" for i in range(1, helpers + 1)] + [root]
    same(raw["kernelLabels"], [f"typechecking declarations [{n}]" for n in labels], "kernel label order")
    marks = {"resolve": ["dependency", "search", "validation"], "reuse": ["replay", "validation"],
             "observer": []}[action]
    seq = raw["intervals"]
    same([e["phase"] for e in seq], marks + ["checking"] * helpers + ["expression", "checking", "install"],
         "unexpected phase or helper count")
    costs = dict.fromkeys(PHASES, 0)
    for event in seq:
        a, b = event["start"], event["stop"]
        same(event, dict(phase=event["phase"], ok=True, start=a, stop=b), "failed or malformed interval")
        require(nat(a) and nat(b) and raw["start"] <= a < b <= raw["stop"], "interval bounds")
        if event["phase"] in costs:
            costs[event["phase"]] += b - a
    expr, parent, install = seq[-3:]
    cursor = expr["start"]
    for event in seq[:-3]:
        require(cursor <= event["start"] and event["stop"] <= expr["stop"], "overlapping expression events")
        cursor = event["stop"]
    require(expr["stop"] <= install["start"] <= parent["start"] < parent["stop"] <= install["stop"],
            "installation boundary")
    # Reconstruct charged elaboration from the gaps instead of trusting any
    # scalar subtraction in checked.json or in the raw command diagnostic.
    cursor, charged = raw["start"], 0
    for event in seq:
        if event["phase"] in ("checking", "search"):
            charged += event["start"] - cursor
            cursor = event["stop"]
    costs.update(raw=raw["stop"] - raw["start"], elaboration=charged + raw["stop"] - cursor)
    same({k: raw[k] for k in COSTS}, costs, "heartbeat counters")
    return dict(name=root, ok=True, split=True, costs=costs, kernel=labels, intervals=seq,
                start=raw["start"], stop=raw["stop"])


def records(log, case, arm):
    lines = log.splitlines()
    policy = list(case.rules) * len(case.ordinals)
    attempts = []
    if arm == "resolve":
        trace = parse(lines.pop(0))
        same(trace, dict(schema="theseus.choices/1", attempts=policy, ordinals=case.ordinals),
             "choice order, visits or ordinals")
        attempts = trace["attempts"]
    require(len(lines) == 4, "unexpected command or missing axiom inventory")
    commands, verified = [], []
    for i, name in enumerate(case.roots()):
        same(lines[i * 2 + 1], f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
             "axiom coverage")
        row = parse(lines[i * 2])
        commands.append(row)
        verified.append(spans(row, name, arm if i == 0 else "observer", case.helpers if i == 0 else 0))
    require(verified[0]["stop"] <= verified[1]["start"], "overlapping measured commands")
    return commands, verified, attempts


def resource(path, command):
    """Only outer time(1) provides CPU and RSS. Precision is centiseconds."""
    raw = text(path)
    def field(name, pattern):
        hits = re.findall("^\t" + re.escape(name) + ": (" + pattern + ")$", raw, flags=re.M)
        require(len(hits) == 1, f"malformed time field {name}")
        return hits[0]
    same(field("Command being timed", ".*"), '"' + command + '"', "outer command")
    same(field("Exit status", "[0-9]+"), "0", "outer process failed")
    def cpu(name):
        return int(Decimal(field(name + " time (seconds)", r"[0-9]+\.[0-9]{2}")) * 100)
    elapsed = field("Elapsed (wall clock) time (h:mm:ss or m:ss)", r"[0-9]+:[0-5][0-9]\.[0-9]{2}")
    minutes, seconds = elapsed.split(":")
    wall = int(minutes) * 6000 + int(Decimal(seconds) * 100)
    rss = int(field("Maximum resident set size (kbytes)", "[0-9]+"))
    require(wall > 0 and rss > 0, "invalid outer timing")
    return dict(wallCs=wall, userCs=cpu("User"), systemCs=cpu("System"), maxKiB=rss)


def setup(out, paths, instrument_build, measured):
    """Source/object associations in the two instrumentation build records."""
    flags = "-j1 -DElab.async=false -R tests/framework/choice -o"
    result = dict(commandCost=None, measured=None)
    if measured:
        require(out in paths, "unreferenced adapter")
        signature(out / "Measured03.sha256", [TOOLS[1], out / "Measured.olean"])
        same(text(out / "Measured03.lean"), text(TOOLS[1]), "changed measurement adapter")
        same(text(out / "Measured03.log"), "", "unexpected adapter diagnostic")
        hook = f"lake env lean {flags} {out}/Measured.olean tests/framework/choice/Measured.lean"
        result["measured"] = resource(out / "Measured03.time", hook)
    if instrument_build is None:
        return result
    evidence = canonical(instrument_build)
    cmd = next(p for p in paths if (p / "CommandCost.olean").is_file())
    signature(evidence / "inputs", [TOOLS[2]])
    signature(evidence / "outputs", [cmd / "CommandCost.olean"])
    for log in [evidence / "stdout", evidence / "stderr"]:
        same(text(log), "", "unexpected setup diagnostic")
    compiler = paths[4].parents[1] / "bin/lean"
    build = f"{compiler} {flags} {cmd}/CommandCost.olean tests/framework/choice/CommandCost.lean"
    same(text(evidence / "cmd"), build + "\n", "instrumentation build")
    result["commandCost"] = resource(evidence / "resource", build)
    return result


def invocation(row, stage, modules, folder, paths):
    elapsed = row["elapsedNs"]
    require(nat(elapsed) and 0 < elapsed <= 240_000_000_000, "stage duration")
    if stage == "replay":
        cmd = ["leanchecker", "-v", *modules]
    else:
        target = folder / modules[STAGES.index(stage)]
        cmd = ["lean", "-j1", "-DElab.async=false", "-R", str(folder), "-o",
               str(target.with_suffix(".olean")), str(target.with_suffix(".lean"))]
    path = paths if stage == "consumer" else [folder, *paths]
    same(row, dict(cmd=cmd, path=os.pathsep.join(map(str, path)), threads="1",
                   status=0, elapsedNs=elapsed), f"{stage} invocation")
    return elapsed


def trial(root, paths, case, arm, pinned, sidecars):
    folder = root / f"{case.name}-{arm}-01"
    modules = ["Measured" + case.name, "Check" + case.name]
    expected = ["inputs.json", "checked.json", *(m + ext for m in modules for ext in (".lean", ".olean")),
                *(s + ext for s in STAGES for ext in (".json", ".log", ".err"))]
    if arm == "reuse":
        expected.append(case.name.lower() + ".json")
    hashes = inventory(folder, expected)
    for m in modules:
        obj = (folder / m).with_suffix(".olean")
        with regular(obj).open("rb") as f:
            require(f.read(14) == b"olean\x04\x014.37.1\0", "object format")
    same(read(folder / "inputs.json"), pinned, "stale or partial pins")
    outer = None
    if sidecars:
        signature(folder.with_suffix(".sha256"), TOOLS)
        command = f"lake env python3 -I -B verification/deterministic/choice/probe.py {case.name} {arm} {folder}"
        outer = resource(folder.with_suffix(".time"), command)
        same(text(folder.with_suffix(".err")), "", "unexpected probe stderr")
    normalized = sources(folder, case, arm)
    times = {}
    for stage in STAGES:
        times[stage] = invocation(read(folder / (stage + ".json")), stage, modules, folder, paths)
        same(text(folder / (stage + ".err")), "", f"unexpected {stage} stderr")
    if outer is not None:
        require(sum(times.values()) <= (outer["wallCs"] + 1) * 10_000_000, "impossible child timing")
    same(text(folder / "audit.log"), "", "unexpected audit diagnostics")
    logged, checked, attempts = records(text(folder / "consumer.log"), case, arm)
    replay = text(folder / "replay.log").splitlines()
    same(replay, ["replaying " + m for m in reversed(modules)], "kernel replay acknowledgements")
    result = dict(case=case.name, arm=arm, candidates=len(attempts), replay=replay,
                  split=True, savingsCredit=False)
    same(read(folder / "checked.json"), dict(result, commands=logged), "probe summary differs")
    if sidecars:
        same(read(folder.with_suffix(".out")), result, "outer summary differs")
    total = {k: sum(row["costs"][k] for row in checked) for k in COSTS}
    return normalized, dict(**result, commands=checked, attempts=attempts, costs=total,
                            artifacts=hashes, outer=outer, stageElapsedNs=times)


def compare(root, paths, case, external, sidecars):
    pinned, objects = inputs(paths, case, external)
    baseline, resolve = trial(root, paths, case, "resolve", pinned, sidecars)
    replayed, reuse = trial(root, paths, case, "reuse", pinned, sidecars)
    same(baseline, replayed, "arms differ outside decision")
    def equal_obj(prefix):
        file = prefix + case.name + ".olean"
        return resolve["artifacts"][file] == reuse["artifacts"][file]
    require(equal_obj("Check") and not equal_obj("Measured"), "unexpected object pairing")
    delta = {k: resolve["costs"][k] - reuse["costs"][k] for k in COSTS}
    delta["candidateVisits"] = resolve["candidates"] - reuse["candidates"]
    # The visited sequence comes from ChoiceTrace.run, once per search leaf.
    # ReadBack uses ordinal indexing. It is charged inside validation in BOTH
    # arms. This comparison does not count every kernel reduction of policies.
    return dict(resolve=resolve, reuse=reuse, resolveMinusReuse=delta,
                ordinals=case.ordinals, selected=[case.rules[i] for i in case.ordinals],
                inputs=pinned, observedObjects=objects)


def reviewed_sources():
    # The expected policy leaf order, resolution loop, direct indexed read
    # and helper set were reviewed for these versions. Avoid carrying those
    # expectations to a changed resolver or a changed receipt consumer.
    paths = [*TOOLS, SRC.parent / "AuditParts.lean", SRC / "ReceiptProfiles.lean",
             *(ROOT / f"Theseus/Framework/{m}.lean"
               for m in ("Revalidate", "Receipt", "ReceiptFile", "ChoiceTrace", "ChoiceMode")),
             *(SRC.parent / f"edits/{m}.lean" for m in ("ReuseCount", "ReuseReset", "Observers")),
             *(SRC / m for m in ("ReceiptCount.lean", "ReceiptReset.lean", "count.json", "reset.json"))]
    observed = {str(p.relative_to(ROOT)): digest(p) for p in paths}
    material = "".join(f"{h}  {path}\n" for path, h in observed.items()).encode()
    same(sha256(material).hexdigest(), "8247e0061911ae47437c69c9bd0c581abe67e81d6742873b15c5386c2a8addfa",
         "unreviewed source revision")
    return observed


def check(folder, prefix=None, lean_path=None, instrument_build=None):
    same(text(ROOT / "lean-toolchain").strip(), "leanprover/lean4:v4.37.1", "toolchain")
    if prefix is None:
        elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
        prefix = elan / "toolchains/leanprover--lean4---v4.37.1"
    folder = canonical(folder)
    paths = environment(folder, prefix, lean_path)
    external = lean_path is not None
    ids = [f"{case.name}-{arm}-01" for case in CASES for arm in ARMS]
    present = {p.name for p in folder.iterdir()}
    wrappers = [i + suffix for i in ids for suffix in (".err", ".out", ".sha256", ".time")]
    adapter = ["Measured03.lean", "Measured03.log", "Measured03.sha256", "Measured03.time"]
    # Reproductions with independently supplied roots can use only probe.py
    # records. Preserve complete sidecar sets where they exist.
    outer = not external or not present.isdisjoint(wrappers)
    measured = not external or not present.isdisjoint(adapter)
    files = (wrappers if outer else []) + (adapter if measured else [])
    if measured or folder in paths and "Measured.olean" in present:
        files.append("Measured.olean")
    same(sorted(present), sorted(ids + files), "unexpected evidence inventory")
    head = {file: digest(folder / file) for file in files}
    reviewed = reviewed_sources()
    results = {case.name: compare(folder, paths, case, external, outer) for case in CASES}
    if not external and instrument_build is None:
        instrument_build = paths[6] / "build-01"
    build = setup(folder, paths, instrument_build, measured)
    return dict(schema="theseus.choice-review/1", evidence=str(folder), artifacts=head,
                leanPath=os.pathsep.join(map(str, paths)),
                setup=build, cases=results, sources=reviewed, roots=[n for c in CASES for n in c.roots()],
                axioms=["propext", "Classical.choice", "Quot.sound"], savingsCredit=False,
                scope=[
                    "One development observation per arm. No clean and warm Lake paired medians.",
                    "Measured commands only. Excludes imports, unmarked commands and whole-module totals.",
                    "Validation, dependency and receipt replay are included in elaboration.",
                    "Only explicit ChoiceTrace visits. No count of internal reductions or other searches.",
                    "CPU is an optional outer process observation. Child records supply durations only.",
                    "Null setup or outer fields mean no independent sidecar check for that step.",
                    "Read-only log consistency. No independent execution or proof of process identity.",
                    "Artifact digests observed now. No original consumer output pins or transitive closure.",
                ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--prefix", type=Path, help="expected Lean installation")
    parser.add_argument("--lean-path", help="absolute consumer LEAN_PATH, including Lake roots, "
                        "then all tool and support roots in order")
    parser.add_argument("--instrument-build", type=Path,
                        help="CommandCost build record directory (optional with --lean-path)")
    parser.add_argument("--against", type=Path)
    args = parser.parse_args()
    try:
        report = check(args.folder, args.prefix, args.lean_path, args.instrument_build)
        if args.against:
            same(report, read(args.against), "changed retained evidence")
        print(json.dumps(report, sort_keys=True, indent=2))
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError) as error:
        sys.exit(f"choice review failed: {error}")
