"""Public checkpoint bindings. Pure descriptors and receipt readers only."""
import ast
from pathlib import Path
import re

import b1_barrier as barrier
import b1_checkpoint_join as join
import b1_coverage as c
import b1_current_build as build
from b1_barrier import capture, integer, same, sha
from b1_coverage import key, need

BASE = c.BASE
ROOT = c.HERE.parents[1]
SELF = BASE + "b1_checkpoint.py"
VIEW = BASE + "b1_checkpoint_join.py"
MATRIX = BASE + "matrix/check.py"
SCHEMA = "theseus.b1-checkpoint/1"
PHASES = (2, 4, 7, 11)
KEYS = [f"checkpoint-{x}" for x in PHASES]
TARGETS = {2: (13, 90), 4: (22, 169), 7: (40, 423), 11: (63, 809)}

# Order of the seven vectors in panel/direct-v1.json. Positions name the actual defining modules.
MODULES = {
    "counted callback": ("framework_counted.py", "CountedDebit CountedBody CountedClient CountedLink CountedWitness"),
    "cursor and drain": ("framework_while.py", "WhileSearch WhileDrain"),
    "protected history": ("ScopedInterface.lean", "CellClient CellNativeLink WorkerSafety ScopedResults CellWitness ScopedResults"),
    "scalar": ("Effect.lean", "Increment IncrementAdapter IncrementAdapter IncrementLink"),
    "two interfaces": ("MixedControls.lean", "Remit RemitLink RemitLink RemitExact RemitExact"),
    "two linked types": ("Mixed.lean", "Mixed.ClassClients Mixed.ClassClients Mixed.ClassLink Mixed.ClassLink "
                         "Mixed.ClassLink Mixed.ClassLink Mixed.Witness Mixed.Witness"),
    "wrapped and signed arithmetic": ("IntegralControls.lean", "AdvanceCode AdjustCode ConversionLink ConversionLink "
                                       "ConversionWitness ConversionWitness"),
}
PREFIX = "Theseus.Applications."
COUNTED = "Checked decreasing callback, open client, link, witness and six controls"
REJECTIONS = ["MissingCount", "ReplayCount", "WrongCount", "StuckRank", "MissingCharge"]


def companions(panel):
    same(list(panel["companions"]), list(MODULES), "panel root groups")
    rows = []
    for group, (path, names) in MODULES.items():
        local = path.endswith(".py")
        prefix = "" if local else PREFIX
        cmd = (["python3", "-B", "tests/"+path] if local else
               ["lake", "env", "lean", "tests/framework/"+path])
        roots = []
        for name, module in zip(panel["companions"][group], names.split(), strict=True):
            source = "tests/framework/"+module if local else (prefix+module).replace(".", "/")
            roots.append(dict(name=prefix+name, module=prefix+module, source=source+".lean"))
        rows.append(dict(group=group, local=local, argv=cmd, roots=roots))
    need(len({r["name"] for g in rows for r in g["roots"]}) == 36, "supplemental scope")
    return rows


def audit(groups):
    public = [item for g in groups if not g["local"] for item in g["roots"]]
    mods = list(dict.fromkeys(item["module"] for item in public))
    return ("\n".join(["import "+m for m in mods] + [""] +
                      ["#print axioms "+r["name"] for r in public])+"\n").encode()


def check_sources(root, src, groups):
    need(Path.cwd() == ROOT and root.is_absolute() and root == root.resolve() and not root.is_relative_to(ROOT)
         and not set(":\r\n\\").intersection(str(root)), "checkpoint workspace")
    for module, path in [(c, BASE+"b1_coverage.py"), (barrier, BASE+"b1_barrier.py"), (join, VIEW),
                         (join.stress, BASE+"b1_stress.py"), (build, build.SELF)]:
        need(Path(module.__file__).resolve() == ROOT/path, "shadowed checkpoint dependency")
    need(Path(__file__).resolve() == ROOT/SELF, "checkpoint installation")
    files = [SELF, VIEW, BASE+"b1_stress.py", MATRIX, BASE+"b1_coverage.py", BASE+"b1_order.py", BASE+"b1_barrier.py", build.SELF,
             "verification/continuation/predecessor.py", "tests/framework_conditions.py",
             "tests/framework/count_down.cpp", "tests/LogicDependencies.lean", "fuzz/source_views.py",
             "scripts/framework_measure.py", "scripts/axiom_report.py", "lean-toolchain",
             "fuzz/proof_campaign.py", "scripts/framework_vc_inventory.py",
             "examples/library/int_list.hpp", "examples/library/search.hpp",
             "examples/library/search_selection.cpp", "Theseus/Library/IntList/Library.lean",
             "Theseus/Library/Search/Library.lean"]
    for g in groups:
        files += [g["argv"][-1], *(r["source"] for r in g["roots"])]
    for f in sorted(set(files)):
        same(build.digest(ROOT/f), src["files"][f]["sha256"], f)


def expansion(matrix, phase, decisions):
    same(matrix["schedule"]["checkpoints"], list(PHASES), "checkpoint schedule")
    need(phase in PHASES, "checkpoint phase")
    ready = [r["id"] for r in matrix["rows"] if r.get("due", r["phase"]) <= phase]
    slots = [s for s in c.slots(matrix, decisions) if s["row"] in ready]
    same(list(dict.fromkeys(s["row"] for s in slots)), ready, "due matrix rows")
    need(len({s["slot"] for s in slots}) == len(slots), "duplicate checkpoint identity")
    return dict(version=matrix["version"], checkpoint=phase, matrix=key(matrix), status="planned",
                decisions=[x for x in decisions if x in ready], slots=slots)


def reservation(src, matrix, name):
    need(name in KEYS, "checkpoint identity")
    item = dict(policy=key([name, key(matrix), src["commit"]]), lane="serial", revision=src["commit"])
    return dict(keys=[name], revision=src["commit"], condition=None, policy=key([item]), lane="serial")


def steps(root, name, matrix_input, groups):
    out = root/name
    cmd = ["python3", "-I", "-B", MATRIX, "--checkpoint", str(matrix_input["checkpoint"]), "--expand"]
    for decision in matrix_input["decisions"]:
        cmd.extend(["--decision", decision])
    unit = "CheckpointRoots"
    steps = []
    def add(argv, **kwargs):
        ordinal = len(steps)
        env = dict(build.environment(), TMPDIR=str(out/f"tmp-{ordinal}"),
                   EPHYRA_REGRESSIONS_DIR=str(out/f"regressions-{ordinal}"), **kwargs)
        steps.append(dict(argv=argv, env=env, cwd=str(ROOT), stdout=f"{ordinal:02}.stdout", stderr=f"{ordinal:02}.stderr"))
    add(cmd)
    for group in groups:
        add(group["argv"])
    add(["lake", "env", "lean", "-j1", "-DElab.async=false", "-R", str(out), "-o",
         str(out/(unit+".olean")), str(out/(unit+".lean"))])
    add(["lake", "env", "leanchecker", "--fresh", "-v", unit], LEAN_PATH=str(out))
    return steps


def bind(root, src, matrix, expanded, groups):
    name = "checkpoint-"+str(expanded["checkpoint"])
    first = steps(root, name, expanded, groups)[0]
    return dict(**reservation(src, matrix, name), argv=first["argv"], env=first["env"], output=name)


def jobs(root, src, reserved, decisions):
    _, matrix, panel = c.policies()
    groups = companions(panel)
    check_sources(root, src, groups)
    result = []
    for phase, name in zip(PHASES, KEYS, strict=True):
        plain = expansion(matrix, phase, [])["slots"]
        same([len({s["row"] for s in plain}), len(plain)], TARGETS[phase], "checkpoint denominator")
        same(reserved[name], reservation(src, matrix, name), name)
        result.append(bind(root, src, matrix, expansion(matrix, phase, decisions), groups))
    return result


def dispatch(root, src, job, decisions):
    """The existing scheduler creates the direct output, scratch dirs, and this exact audit source."""
    _, matrix, panel = c.policies()
    groups = companions(panel)
    check_sources(root, src, groups)
    phase = PHASES[KEYS.index(job["output"])]
    expanded = expansion(matrix, phase, decisions)
    same(job, bind(root, src, matrix, expanded, groups), "checkpoint command")
    return steps(root, job["output"], expanded, groups), {"CheckpointRoots.lean": audit(groups)}


def reports(text, groups):
    expected = [r["name"] for g in groups if not g["local"] for r in g["roots"]]
    found = []
    lines = iter(text.splitlines())
    for line in lines:
        if not line.strip():
            continue
        match = re.fullmatch(r"'(\S+)' (depends on axioms: .*|does not depend on any axioms)", line.strip())
        need(match, "unexpected companion audit output")
        name, suffix = match.groups()
        if suffix.startswith("depends"):
            while not suffix.endswith("]"):
                continuation = next(lines, "")
                need(continuation.startswith(" "), "truncated axiom report")
                suffix += " "+continuation.strip()
            detail = re.fullmatch(r"depends on axioms: \[([^\[\]]+)\]", suffix)
            need(detail and {s.strip() for s in detail[1].split(",")} <=
                 {"propext","Classical.choice","Quot.sound"}, "unexpected companion axiom")
        found.append(name)
    same(found, expected, "audited project declarations")


def script(group, text):
    lines = text.splitlines()
    need("error:" not in text, "companion error")
    if group == "counted callback":
        same([x for x in lines if x.startswith("Checked decreasing callback")], [COUNTED], "counted control")
    elif group == "cursor and drain":
        matching = [x for x in lines if x.startswith("While checks ")]
        need(len(matching) == 1, "while companion marker")
        data = re.fullmatch(r"While checks (\{[^{}]+\}) (\{[^{}]+\}) (\[.*\])", matching[0])
        need(data, "while companion shape")
        for part in data.groups()[:2]:
            table = ast.literal_eval(part)
            same(sorted(table), ["assisted", "attempted", "closed"], "while classes")
            need(integer(table["closed"]) + integer(table["assisted"]) == 16 == integer(table["attempted"]),
                 "while condition count")
        same(ast.literal_eval(data[3]), REJECTIONS, "while rejections")


def read_bytes(path):
    need(path.resolve(strict=True) == path and path.is_file() and path.stat().st_nlink == 1, "aliased checkpoint file")
    return path.read_bytes()


def archive(folder, recipe, expanded, groups, stamp):
    """Bind the ordered controller stream, including every child cost and both raw outputs."""
    need(folder.resolve(strict=True) == folder, "indirect checkpoint output")
    data = capture(folder/"commands.json", stamp["sha256"])
    need(type(data) is list and len(data) == len(recipe) == 10, "checkpoint commands")
    same(stamp["sha256"], c.digest(c.encode(data)+b"\n"), "canonical checkpoint receipt")
    names = {"commands.json", "CheckpointRoots.lean", "CheckpointRoots.olean"}
    outputs = {}
    end = stamp["startNs"]
    for i, (expected, row) in enumerate(zip(recipe, data, strict=True)):
        for dirname in (f"tmp-{i}", f"regressions-{i}"):
            names.add(dirname)
            path = folder/dirname
            need(path.resolve(strict=True) == path and path.is_dir() and not list(path.iterdir()),
                 "unreviewed residual or indirect checkpoint scratch")
        cmd = {**expected}
        for stream in ("stdout", "stderr"):
            rel = expected[stream]
            names.add(rel)
            raw = read_bytes(folder/rel)
            cmd[stream+"Sha256"] = c.digest(raw)
            if stream == "stdout":
                outputs[i] = raw
            else:
                need(not raw, "checkpoint stderr")
        costs = {f: integer(row[f], int(f in ("startNs","endNs","peakKiB"))) for f in
                 ("startNs","endNs","peakKiB","userUs","systemUs")}
        need(end <= costs["startNs"] < costs["endNs"] <= stamp["endNs"], "checkpoint chronology")
        end = costs["endNs"]
        if i == len(data)-2:
            obj = read_bytes(folder/"CheckpointRoots.olean")
            need(obj.startswith(b"olean\x04\x014.37.1\0") and len(obj)>128, "checkpoint module")
            cmd["module"] = c.digest(obj)
            raw = read_bytes(folder/"CheckpointRoots.lean")
            need(raw == audit(groups), "changed audit source")
            cmd["source"] = c.digest(raw)
        same(row, dict(**cmd, **costs, exit=0), "checkpoint child")
    same(sorted(p.name for p in folder.iterdir()), sorted(names), "checkpoint output inventory")
    need(outputs[0] == c.encode(expanded)+b"\n", "stale matrix expansion or wrong decisions")
    roots, records = [], []
    for i, g in enumerate(groups, 1):
        script(g["group"], outputs[i].decode())
        roots.extend([r["name"] for r in g["roots"]])
        records.append(dict(group=g["group"], command=i, record=key(data[i]), roots=g["roots"]))
    reports(outputs[len(data)-2].decode(), groups)
    same(outputs[len(data)-1].decode().splitlines(), ["replaying CheckpointRoots with --fresh"], "fresh audit")
    return dict(roots=roots, groups=records, module=data[-2]["module"], replay=key(data[-1]),
                charges=dict(commands=len(data), childrenNs=sum(r["endNs"]-r["startNs"] for r in data),
                             peakChildKiB=max(r["peakKiB"] for r in data),
                             userUs=sum(r["userUs"] for r in data), systemUs=sum(r["systemUs"] for r in data)))


def check(root, src, job, decisions, context):
    """Require a live independently checked context. No imports, commands or receipts from prior runs."""
    _, matrix, panel = c.policies()
    name = job["output"]
    recipe, _ = dispatch(root, src, job, decisions)
    stamp = context.barrier["stamps"][name]
    same(stamp["command"], key(job), "checkpoint stamp")
    expanded = expansion(matrix, PHASES[KEYS.index(name)], decisions)
    evidence = archive(root/name, recipe, expanded, companions(panel), stamp)
    return join.reconcile(src, job, matrix, panel, expanded, evidence, context)
