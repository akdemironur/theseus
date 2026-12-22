"""Data-only serial B1 extension recipes. Never loads an old driver as a checker."""
import ast
from pathlib import Path
import os
import re

import b1_publicroots as p
import b1_current_build as b
import b1_extension_view as v
from b1_current_build import digest, same
from b1_coverage import need, key

ROOT = p.ROOT
SELF = "verification/deterministic/b1_extensions.py"
VIEW = "verification/deterministic/b1_extension_view.py"
PLAN = "scripts/framework_accept_plan.py"
SCHEMA = "theseus.b1-extensions/1"
OWNER = "Checks Program Open Link Witness"
CLIENT = "Program Use Audit Linked Witness"
HISTORY = "Program Caller Audit Link Witness"
# Public script, stream, variants, good modules, audited declarations, bad modules.
# No reserved operands here. variant_plan supplies origin- and variant-specific changes.
BATCHES = {
    "sources": [
        ("source_views", "source_views", "original callee update", "Program Library Evidence Audit", 3, ""),
        ("slot_sites", "source_views", "moved",
         "Theseus.Library.RefArray.Library Theseus.Applications.Slots.Selected Program Inspect", 2, ""),
        ("integral_casts", "guard", "reference method", "Program Header Body Link Witness Checks", 3, ""),
    ],
    "orders": [
        ("argument_orders --report-d1", "argument_orders", "orders", "Program Body Evidence Audit", 6, "Wrong"),
    ],
    "ownership": [
        ("disposal", "dynamic", "array", "Library Body Program Link Witness Audit", 8,
         "Wrong MissingOwner OmittedRelease"),
        ("effect_clients", "effect_clients", "effect", "Program Library Body Caller Link Evidence Audit", 7, "Limit"),
        ("borrowed", "effect_clients", "borrow", "Program Library Body Link Evidence Audit", 4, "Duplicate"),
        ("renewals", "effect_clients", "renew", "Program Site Body Repair RenewalEntry Witness Audit", 5,
         "Missing Reserved Stale WithoutOwner LostOwner Duplicate"),
    ],
    "conditions": [
        ("condition_proofs", "reverse", "conditions", "Program Clearing SlotUpdate Releasing Check", 9,
         "Cost Incorrect Rank Replay Weak"),
        ("branch_vcs", "effect_clients", "branch", "Header BranchProof Program Caller Link Witness Audit Final", 7,
         "Weak Wrong"),
        ("while_vcs", "search", "cursor clear",
         "SearchImage SearchUse IntListImage IntListUse ScanSymbols WhileSearch WhileDrain Concrete Witness Check", 8,
         "MissingRank ReplayRank"),
        ("range_proofs", "reverse", "paint reverse", "Program Body Witness Audit", 3, ""),
    ],
    "exceptions": [
        ("member_unwind", "guard", "first between last", "Program Proof Witness Checks", 3, ""),
        ("exception_boundary", "guard", "call-catch call-stop ctor-catch ctor-stop", "Program Proof Result Witness Audit",
         5, ""),
    ],
    "collections": [
        ("range_clients", "reverse", "paint reverse", CLIENT + " Body LinkAudit", 6, ""),
        ("borrowed_clients", "queue", "queue", CLIENT, 7, ""),
        ("circular_clients", "ring", "direct", CLIENT, 7, ""),
        ("circular_clients --traversal", "ring", "loop", CLIENT, 7, ""),
    ],
    "owners": [
        ("automatic_owner --variant all", "unique", "original base combined", OWNER, 4, ""),
        ("automatic_owner --variant gated", "unique", "gated", OWNER + " Refute", 5, "Wrong"),
        ("automatic_owner --family list", "list", "original", OWNER, 4, ""),
        ("automatic_owner --family list --variant gated", "list", "gated", OWNER + " Refute", 5, "Wrong"),
        ("mixed_locals --returns", "source_views", "list unique", "Program Open Link Witness Audit", 7, ""),
        ("mixed_locals --series", "source_views", "list unique", "Program Open Link Witness Audit", 7, ""),
        ("mixed_locals", "source_views", "list unique", "Program Open Link Witness Audit", 7, ""),
    ],
    "contracts": [
        ("automatic_guard", "guard", "original conditional", OWNER, 4, ""),
        ("search_clients --controls", "search", "direct guarded", "Program Caller Audit Link", 5, "Wrong Capacity Ambiguous"),
        ("history_clients --controls", "history", "direct guarded", HISTORY, 8, "Wrong Missing Ambiguous"),
        ("history_clients --controls --rollback", "mini", "direct", HISTORY, 8, "Wrong"),
    ],
    "growth": [
        ("growth_body --control", "mini", "body increment", "Program Audit", 2, ""),
    ],
    "workers": [
        ("scoped_clients", "scoped_clients", "workers", "Audit Body Caller Contract Evidence Job Library Link Program Safety ScopedRun",
         8, "Reject"),
    ],
}
NAMES = ["extension-" + g for g in BATCHES]
KEYS = ["legacy/" + n for n in NAMES]
COMMANDS = dict(sources=19, orders=6, ownership=19, conditions=23, exceptions=20,
                collections=20, owners=32, contracts=24, growth=6, workers=6)


def public(script, stream, variants, modules, reports, reject=""):
    return dict(script=script.split(), stream=stream, variants=variants.split(), modules=modules.split(),
                reports=reports, reject=reject.split())


def totals(e):
    """Independent of outputs, including special cases where two programs share one proof inventory."""
    n = 2 * len(e["variants"])
    if e["script"][0] == "slot_sites":
        return [2, 0, 4, 4]
    if e["script"][0] == "while_vcs":
        return [4, 16, 16, 4]
    rows = [v.variant_plan(e, i, a) for i in range(2) for a in e["variants"]]
    return [n, 4*sum(bool(mods) for _, _, mods, _, _ in rows),
            sum(a[-1] for a in rows), sum(len(a[-2]) for a in rows)]


def sources(root, src):
    need(Path.cwd() == ROOT and root.is_absolute() and root.resolve() == root
         and not root.is_relative_to(ROOT) and not set(":\r\n\\").intersection(str(root)), "external workspace")
    for path, f in [(SELF, __file__), (VIEW, v.__file__), (b.SELF, b.__file__), (p.SELF, p.__file__)]:
        same(str(Path(f).resolve()), str(ROOT / path), "reader " + path)
        same(digest(ROOT / path), src["files"][path]["sha256"], path)
    # The runtime handoff compares the actual plan bytes before interpreting any selectors.
    for path, pin in p.RECIPES.items():
        same(src["files"][path]["sha256"], pin, "published plan")
    for g, entries in BATCHES.items():
        columns = zip(*(totals(public(*e)) for e in entries), strict=True)
        same(list(map(sum, columns)), v.EXTENSION_TOTALS[g], "public denominator " + g)


def reservation(src, name):
    need(name in NAMES, "unknown extension")
    item = dict(policy=key([p.c.policies()[0]["plan_sha256"], name]), lane="serial", revision=src["commit"])
    return dict(keys=["legacy/" + name], lane="serial", revision=src["commit"], condition=None, policy=key([item]))


def start(group):
    gens = sorted({s if s in v.STREAMS else "proofs" for _, s, *_ in BATCHES[group]})
    return ["cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml",
            *(a for x in gens for a in ("--example", x))]


def step(root, out, i, cmd, options):
    env = dict(p.steps(root, "ordinary")[0]["env"])
    env.update(TMPDIR=str(out / "tmp"), EPHYRA_REGRESSIONS_DIR=str(out / f"regressions-{i}"))
    env.update({k: str(x) for k, x in options.items()})
    return dict(argv=list(map(str, cmd)), cwd=str(ROOT), env=env, log=f"{i:03}.log")


def bind(root, src, group):
    name = "extension-" + group
    out = "legacy-" + name
    first = step(root, root / out, 0, start(group), {})
    return dict(**reservation(src, name), output=out, argv=first["argv"], env=first["env"])


def jobs(root, src, reserved):
    sources(root, src)
    same(reserved[b.KEY], b.reservation(src), "build owner")
    same(reserved["legacy/ordinary"], p.reservation(src, "ordinary"), "ordinary owner")
    for name, k in zip(NAMES, KEYS, strict=True):
        same(reserved[k], reservation(src, name), k)
    return [bind(root, src, g) for g in BATCHES]


def _literal(expr):
    if isinstance(expr, ast.Constant) and type(expr.value) in (int, str):
        return expr.value
    if isinstance(expr, ast.Name) and expr.id in ("OWNER", "CLIENT", "HISTORY"):
        return dict(OWNER=OWNER, CLIENT=CLIENT, HISTORY=HISTORY)[expr.id]
    need(isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add), "nonliteral extension selector")
    a, b = _literal(expr.left), _literal(expr.right)
    need(type(a) is type(b) is str, "bad concatenation")
    return a+b


def _assignment(tree, label):
    obj, = (n.value for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1
            and isinstance(n.targets[0], ast.Name) and n.targets[0].id == label)
    return obj


def _selectors(raw, group):
    """Use only after authentication. Interpret literal data for one owner, never evaluate the recipe."""
    tree = ast.parse(raw)
    obj = _assignment(tree, "EXTENSIONS")
    need(isinstance(obj, ast.Dict), "extension assignment")
    keys = [_literal(k) for k in obj.keys]
    same(sorted(keys), sorted(BATCHES), "extension groups")
    entries = obj.values[keys.index(group)]
    need(isinstance(entries, (ast.List, ast.Tuple)), "extension list")
    rows = []
    for call, expected in zip(entries.elts, BATCHES[group], strict=True):
        need(isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id == "extension"
             and len(call.args) in (7, 8) and (not call.keywords or
                 (len(call.args) == 7 and [arg.arg for arg in call.keywords] == ["reject"])),
             "extension literal")
        script, stream, point, seed, *rest = map(_literal, call.args)
        if call.keywords:
            rest.append(_literal(call.keywords[0].value))
        e = public(script, stream, *rest)
        same(e, public(*expected), "unreviewed extension selector")
        need(type(point) is str and re.fullmatch(r"[0-9]+:[0-9]+", point) and type(seed) in (int, str)
             and re.fullmatch("[0-9]+", str(seed)), "release operands")
        rows.append(dict(**e, replay=point, seed=seed))
    slot = _literal(_assignment(tree, "SLOT_RUN")) if group == "sources" else None
    d1 = None
    if group == "orders":
        fn, = (n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "extension_observations")
        point, = (n.comparators[0].value for n in ast.walk(fn) if isinstance(n, ast.Compare)
                  and isinstance(n.left, ast.Name) and n.left.id == "point" and isinstance(n.ops[0], ast.Eq)
                  and isinstance(n.comparators[0], ast.Constant))
        label, = (n.value for n in ast.walk(fn) if isinstance(n, ast.Constant) and isinstance(n.value, str)
                  and re.fullmatch("[a-f0-9]{64}", n.value))
        same(point, rows[0]["replay"], "order replay")
        d1 = dict(point=point, source=label)
    return rows, slot, d1


def _release(root, src, job, review, current, ordinary, lo):
    """current and ordinary are independently authenticated check verdicts from this B1 run."""
    sources(root, src)
    group = job["output"].removeprefix("legacy-extension-")
    same(job, bind(root, src, group), "extension reservation")
    need(type(lo) is int and re.fullmatch("[a-f0-9]{64}", review), "scope and clock")
    first = p.steps(root, "ordinary")[0]
    predecessor = dict(**p.reservation(src, "ordinary"), output="legacy-ordinary",
                       argv=first["argv"], env=first["env"])
    for stamp, schema, expected in [(current, b.SCHEMA, b.bind(root, src, b.reservation(src))),
                                    (ordinary, p.SCHEMA, predecessor)]:
        need(stamp["schema"] == schema and stamp["status"] == "checked-observations"
             and stamp["acceptance"] is False and re.fullmatch("[a-f0-9]{64}", stamp["observation"])
             and type(stamp["endNs"]) is int and 0 < stamp["endNs"] <= lo, "unauthenticated predecessor")
        same([stamp[f] for f in ("revision", "tree", "review", "command")],
             [src["commit"], src["tree"], review, key(expected)], "same-run predecessor")
    artifacts = b.artifacts(root / b.OUTPUT, src)
    same(artifacts, {k: current[k] for k in artifacts}, "shared imports at the current build")
    cli = current["result"]["cli_sha256"]
    for f in [ROOT / b.CLI, root / b.OUTPUT / "theseus"]:
        same(digest(f), cli, "build executable")
    earlier = root / predecessor["output"]
    receipt = p.c.read(earlier / "receipt.json", ordinary["observation"])
    for k in ("revision", "tree", "review", "command", "endNs", "result", "schema"):
        same(receipt[k], ordinary[k], "ordinary handoff " + k)
    same([receipt["stage"], receipt["build"], receipt["exit"]], ["ordinary", current["observation"], 0],
         "ordinary source")
    need(type(receipt["startNs"]) is int and current["endNs"] <= receipt["startNs"] < ordinary["endNs"],
         "ordinary chronology")
    hashes, contents = p.inventory(earlier, "ordinary", [first])
    same(contents, receipt["artifacts"], "ordinary archive")
    for path in [*p.RECIPES, "tests/framework_slot_sites.py", "tests/LogicDependencies.lean",
                 "scripts/framework_vc_inventory.py", "scripts/axiom_report.py",
                 *(f for f in src["files"] if f.startswith("fuzz/") and
                   (f.endswith((".py", ".rs")) or f in ("fuzz/Cargo.lock", "fuzz/Cargo.toml")))]:
        same(digest(ROOT / path), src["files"][path]["sha256"], "released input " + path)
    v.check_ordinary_extensions(earlier / "000.log", group)
    same(digest(earlier / "000.log"), hashes["000.log"], "ordinary log")
    if group == "collections":
        v.fixed_replays(earlier / "tmp")
    raw = (ROOT / PLAN).read_bytes()
    same(p.c.digest(raw), p.RECIPES[PLAN], "released script")
    entries, slot, d1 = _selectors(raw, group)
    return group, entries, slot, d1, cli


def growth(row, folder, src):
    # Constrain every module before forming any replay argv and bind the whole ordered dirty cut.
    base = "Theseus.Library.Mini.Library"
    files, dirty = {}, set()

    def visit(name):
        if name in files:
            return
        rel = name.replace(".", "/") + ".lean"
        data = (ROOT / rel).read_bytes()
        same(p.c.digest(data), src["files"][rel]["sha256"], "growth dependency")
        children = re.findall(r"^(?:public )?import (Theseus[.\w]*)", data.decode(), re.M)
        for other in children:
            visit(other)
        if name == base or dirty.intersection(children):
            dirty.add(name)
        files[name] = p.c.digest(data)

    visit("Theseus.Applications.Growth.Body")
    same(row["rebuilt"], [m for m in files if m in dirty], "growth rebuild")
    same(row["sources"], {n: f for n, f in files.items() if n != base}, "growth inputs")
    for m in files:
        rel = m.replace(".", "/")
        if m in dirty:
            raw = folder / (rel + ".lean")
            if m == base:
                need(row["header_sha256"] in raw.read_text(), "growth library header")
            else:
                same(digest(raw), files[m], "growth source")
        else:
            link = folder / (rel + ".olean")
            same(os.readlink(link), str(ROOT / ".lake/build/lib/lean" / (rel + ".olean")), "growth support")


def lean_path(value):
    paths = [Path(s) for s in value.split(os.pathsep)]
    build = ROOT / ".lake/build/lib/lean"
    need(value and "\n" not in value and "" not in value.split(os.pathsep)
         and build in paths and all(p.is_absolute() and ".." not in p.parts and
                                    (p.is_relative_to(ROOT / ".lake") or p == b.prefix() / "lib/lean")
                                    for p in paths), "non-project Lean path")
    return value


class _Stage:
    """Each yield describes one raw command. send(measurement) only after its merged log is closed."""
    def __init__(self, root, src, out, slot, d1, cli, lo):
        self.root, self.src, self.out = root, src, out
        self.slot_run, self.d1, self.cli = slot, d1, cli
        self.last, self.i, self.folders = lo, 0, set()

    def call(self, *cmd, **options):
        expected = step(self.root, self.out, self.i, cmd, options)
        # Yield an independent copy, never inspect a worker-supplied replacement command.
        row = yield dict(expected, argv=expected["argv"][:], env=expected["env"].copy())
        path = self.out / expected["log"]
        p.commands([expected], [row], {expected["log"]: digest(path)}, self.last, row["endNs"])
        self.i += 1
        self.last = row["endNs"]
        return path

    def claim(self, folder):
        need(folder.parent == self.out / "tmp" and folder.resolve(strict=True) == folder
             and folder not in self.folders, "aliased generated directory")
        self.folders.add(folder)

    def growth(self, row, folder):
        growth(row, folder, self.src)


def summary(group, batches):
    names = [e[0] for e in BATCHES[group]]
    same(list(batches), names, "extension order")
    labels = ("cases", "native", "reports", "rejected")
    for e in BATCHES[group]:
        got = batches[e[0]]
        same([got[k] for k in labels], totals(public(*e)), "batch " + e[0])
        need(sum(got["observations"].values()) == got["cases"], "outcome partition")
    counts = {k: sum(r[k] for r in batches.values()) for k in labels}
    same(list(counts.values()), v.EXTENSION_TOTALS[group], "extension totals")
    mismatches = sum(r["observations"].get("D1 mismatch", 0) for r in batches.values())
    need(mismatches == 0 or (group == "orders" and mismatches == 1), "mismatch scope")
    return dict(**counts, batches=batches, batchOrder=names, mismatchedCases=mismatches)


def dispatch(root, src, job, review, current, ordinary, lo):
    """Advance only after the caller has authenticated B1 release and both prerequisite observations."""
    group, entries, slot, d1, cli = _release(root, src, job, review, current, ordinary, lo)
    ctx = _Stage(root, src, root / job["output"], slot, d1, cli, lo)
    yield from ctx.call(*start(group))
    if group in ("ownership", "owners"):
        driver, label = {
            "ownership": ("disposal", "Disposal generator, eligibility, replay and shrink checks passed"),
            "owners": ("mixed_locals", "mixed locals generator, branch variation, shrinker and replay passed"),
        }[group]
        log = yield from ctx.call(*v.PY, f"fuzz/{driver}.py", "--check")
        need(log.read_text().splitlines().count(label) == 1, "generator checks")
    log = yield from ctx.call("lake", "env", "printenv", "LEAN_PATH")
    path = lean_path(log.read_text().strip())
    batches = {}
    for e in entries:
        label = " ".join(e["script"])
        begin = ctx.i
        result = yield from v.extension_batch(ctx, e, path)
        batches[label] = dict(**result, firstCommand=begin, endCommandExclusive=ctx.i)
    same(ctx.i, COMMANDS[group], "top-level command denominator")
    return summary(group, batches)


def _link(out, f, group):
    rel = f.relative_to(out)
    target = Path(os.readlink(f))
    build = ROOT / ".lake/build/lib/lean"
    if rel.parts[0] == "tmp" and f.name in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        need(len(rel.parts) >= 3 and target == ROOT / f.name, "wrong toolchain mount")
    elif group == "growth" and rel.parts[0] == "tmp" and f.suffix == ".olean" and "Theseus" in rel.parts:
        need(target == build.joinpath(*rel.parts[rel.parts.index("Theseus"):]), "growth product mount")
    elif group == "sources" and rel.parts[0] in ("moved-0", "moved-1"):
        sub = Path(*rel.parts[1:])
        if sub == Path("lean-toolchain"):
            same(str(target), str(ROOT / sub), "site toolchain")
        else:
            need(sub.parts and sub.parts[0] == "Theseus" and target == build / sub, "site support")
            lib, selected = Path("Theseus/Library/RefArray"), Path("Theseus/Applications/Slots")
            need(sub != Path("Theseus") and sub not in {lib, selected, lib.parent, selected.parent},
                 "site implementation mount")
            if sub.parent == lib:
                need(sub.stem in {"Public", "Model", "Syntax", "Layout"}, "site library leak")
            if sub.parent == selected:
                need(sub.stem == "Body", "site selection leak")
    else:
        raise ValueError("unrecognized extension link")
    need(target.resolve(strict=True) == target, "indirect mount target")
    return ["mount", str(target), digest(target) if target.is_file() else None]


def inventory(out, group, n):
    files = {"commands.json", *(f"{i:03}.log" for i in range(n))}
    dirs = {"tmp", *(f"regressions-{i}" for i in range(n))}
    if group == "sources":
        dirs.update(("moved-0", "moved-1"))
    need(out.resolve(strict=True) == out, "stage path")
    same(sorted(f.name for f in out.iterdir() if f.name != "receipt.json"), sorted(files | dirs), "stage layout")
    hashes = {}
    for f in out.rglob("*"):
        rel = f.relative_to(out).as_posix()
        if rel == "receipt.json":
            continue
        if f.is_symlink():
            hashes[rel] = _link(out, f, group)
        elif f.is_dir():
            hashes[rel] = None
        else:
            need(f.is_file() and f.stat().st_nlink == 1, "aliased extension file")
            hashes[rel] = digest(f)
    need(all(hashes[x] is None for x in dirs) and all(type(hashes[x]) is str for x in files), "missing raw files")
    return hashes


def supervisor(root, src, job, review, current, ordinary, lo, hi):
    """Receipt reconstruction from raw stage outputs without executing any driver or campaign."""
    name = job["output"].removeprefix("legacy-")
    need(name in NAMES and job["output"] == "legacy-" + name, "extension key")
    out = root / job["output"]
    command_file = out / "commands.json"
    rows = p.c.read(command_file, digest(command_file))
    group = name.removeprefix("extension-")
    need(type(rows) is list and len(rows) == COMMANDS[group], "stage records")
    hashes = inventory(out, group, len(rows))
    commands = dispatch(root, src, job, review, current, ordinary, lo)
    recipe = []
    try:
        item = next(commands)
        for record in rows:
            recipe.append(item)
            item = commands.send(record)
    except StopIteration as stop:
        result = stop.value
    else:
        raise ValueError("unfinished extension command list")
    costs = p.commands(recipe, rows, hashes, lo, hi)
    same(key(inventory(out, group, len(rows))), key(hashes), "archive during observation")
    return dict(schema=SCHEMA, stage=name, command=key(job), cwd=str(ROOT), revision=src["commit"], tree=src["tree"],
                review=review, build=current["observation"], ordinary=ordinary["observation"], startNs=lo,
                endNs=hi, exit=0, commands=hashes["commands.json"], artifacts=key(hashes), costs=costs, result=result)


def check(root, src, job, review, before, current, ordinary):
    """Read-only, given a separately sealed stage row and checked prerequisite observations."""
    name = job["output"].removeprefix("legacy-")
    need(name in NAMES, "stage name")
    same(job, bind(root, src, name.removeprefix("extension-")), "extension identity")
    path = root / job["output"] / "receipt.json"
    need(path.stat().st_nlink == 1, "linked receipt")
    receipt = p.c.read(path, before["sha256"])
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "sealed extension")
    same(receipt, supervisor(root, src, job, review, current, ordinary, lo, hi), "extension receipt")
    same(digest(path), before["sha256"], "receipt drift")
    return dict(**receipt, status="checked-observations", acceptance=False, newBodyCredits=0, observation=before["sha256"])
