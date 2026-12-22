"""Data only. Six released public stages at B1, never a driver or a historical reader."""
import os
from pathlib import Path
import re
import shutil

import b1_coverage as c
import b1_current_build as b
from b1_coverage import key, need
from b1_current_build import digest, same

ROOT = b.snap.ROOT
SELF = "verification/deterministic/b1_publicroots.py"
SCHEMA = "theseus.b1-publicroots/1"
NAMES = ("translations", "tutorial", "ordinary", "central-replay", "synthetic-replay", "differential")
KEYS = ["legacy/" + name for name in NAMES]
RECIPES = {
    "scripts/framework_accept.py": "2059a496b1c33fa28e65409e214ccfa6a9fe7fc5a5d22d79ed033a44e66e439a",
    "scripts/framework_accept_plan.py": "2e4189f134a9a950063325280dc4041d5b24a1aa8e54ed17ee09081f7e527954",
}
TOOLS = "bash printenv dirname cat cp mv mkdir grep sed wc timeout cmp mktemp rm git sha256sum clang++-22".split()
COVERAGE = "Trace table, outcome counts and proof inventory match COVERAGE.md"
SMOKE = "two conflicting synthetic cases and one fresh root checked"
EXTERNAL = "External driver checked both answers, stale inputs, reports and evidence controls"
TUTORIAL = {
    "Verified receipt.cpp with result 20, including link, safety, witness and dependency audit": 1,
    "Verified checkout.cpp with result 14, including link, safety, witness and dependency audit": 2,
    "Tutorial passed stale, bound and answer controls, two callers and custom framing.": 1,
}
# Public literal declarations and extra_imports from the pinned plan, without importing it.
RUST = [[1, 0, 5], [5, 1, 0], [55, 0, 203], [168, 90, 0]]
ORDINARY = (
    "frontend: 46 translation checks, 1 low-fuel check, 9 lifetime executions, "
    "4 rollback histories, 334 object and exception executions, 12 template, constant and "
    "floating executions, 4 library executions, 177 rejection checks passed",
    "CLI passed 67 single-file examples, 1 module example, 131 saved regressions, "
    "18 trace/fuel checks and 207 other probes",
    "Exploration passed 222 CLI checks",
)
PY = ["python3", "-B"]

def extra_imports():
    yield "Trial/Program", "Theseus/Trial/penalty.cpp", "Trial.program", []
    yield "Trial/Tariff/Program", "Theseus/Trial/Tariff/meter.cpp", "Trial.Tariff.program", []
    yield "Trial/Dial/Program", "Theseus/Trial/Dial/dial.cpp", "Trial.Dial.program", []
    def application(name, stem, key, *flags):
        return "Applications/" + name, "tests/framework/" + stem, "Applications." + key, list(flags)
    yield application("SignedProgram", "signed.cpp", "signedProgram")
    for key in ("strict", "permitted", "gate", "declined"):
        yield application("Stop" + key.capitalize(), key + ".cpp", "Stop." + key)
    yield application("HistoryGuard", "history_guard.cpp", "historyGuard",
                      "--link", "examples/library/mini_vector.hpp", "--include", "examples/library")
    yield application("SeekGuarded", "search_guarded.cpp", "SeekClient.guardedProgram",
                      "--link", "examples/library/search.hpp", "--include", "examples/library",
                      "--instantiate", "examples/library/search_selection.cpp")
    yield application("StrideHeader", "stride.hpp", "Stride.library", "--library")
    external = ("_Z10enter_roomv", "_Z9exit_roomv", "_Z11launch_tickRi", "_Z11launch_pairRi",
                "_Z9wait_tickv", "_Z9wait_pairv")
    yield application("StrideProgram", "stride.cpp", "Stride.program", "--link", "tests/framework/stride.hpp",
                      *(a for key in external for a in ("--external", key)))



def steps(root, name):
    """Exact ordered descriptors, including each ordered pair of generated and checked files."""
    need(name in NAMES, "unsupported legacy stage")
    out, cli = root / ("legacy-" + name), root / b.OUTPUT / "theseus"
    # Match the released whitelist, retaining the caller's Cargo and Rustup search roots.
    base = dict(b.environment())
    for k in ("PATH", "HOME", "RUSTUP_HOME", "ELAN_HOME", "CARGO_HOME"):
        base.pop(k, None)
        if k in os.environ:
            base[k] = os.environ[k]
    rows = []

    def step(*cmd, **options):
        i = len(rows)
        env = dict(base, TMPDIR=str(out / "tmp"), EPHYRA_REGRESSIONS_DIR=str(out / f"regressions-{i}"),
                   THESEUS=str(cli))
        env.update({k: str(v) for k, v in options.items()})
        rows.append(dict(argv=list(map(str, cmd)), cwd=str(ROOT), log=f"{i:03}.log", env=env))

    if name == "translations":
        step(*PY, "scripts/library_imports.py")
        for module, source, ident, flags in extra_imports():
            src = module + ".lean"
            options = ["--name", "Theseus." + ident, *flags]
            step(cli, "import", source, out / src.replace("/", "-"), *options, "--write")
            step(cli, "import", source, ROOT / "Theseus" / src, *options)
        step(*PY, "tests/library_probes.py", "--native")
        step(*PY, "tests/framework_import.py")
    elif name == "tutorial":
        path = os.pathsep.join(map(str, [b.prefix() / "bin", out / "tools"]))
        step(*PY, "scripts/logic_tutorial.py", "--clean")
        step("lean", "--print-prefix")
        step("lake", "env", "printenv", "LEAN_PATH", PATH=path)
        step("bash", "tests/framework_driver.sh", PATH=path)
        step("bash", "examples/tutorial/check.sh", ROOT, PATH=path)
    elif name == "ordinary":
        step("scripts/check.sh")
    elif name == "central-replay":
        opts = dict(LEAN_PATH=out, LEAN_NUM_THREADS=2)
        step("lake", "env", "lean", "-o", out / "tests/Audit.olean", "tests/Audit.lean")
        step("lake", "env", "lean", "--run", "scripts/ReplayInventory.lean", "--closure", "tests.Audit", **opts)
        step("lake", "env", "leanchecker", "--fresh", "-v", "tests.Audit", **opts)
    elif name == "synthetic-replay":
        step(*PY, "tests/framework_replay.py", "--smoke")
    else:
        step("scripts/check.sh", "--fuzz", EPHYRA_SEED="20261218")
        step(*PY, "fuzz/coverage.py", "--check", out / "000.log")
    return rows


def reservation(src, name):
    need(name in NAMES, "unsupported stage")
    launch = c.policies()[0]
    item = dict(policy=key([launch["plan_sha256"], name]), lane="serial", revision=src["commit"])
    return dict(keys=["legacy/" + name], lane="serial", revision=src["commit"], condition=None, policy=key([item]))


def jobs(root, src, reserved):
    need(Path.cwd() == ROOT and Path(__file__).resolve() == ROOT / SELF, "public stage resolver")
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(ROOT)
         and not any(ch in str(root) for ch in ":\r\n\\"), "external root")
    same(reserved[b.KEY], b.reservation(src), "current build")
    for path in [SELF, b.SELF, *RECIPES]:
        actual = digest(ROOT / path)
        same(src["files"][path]["sha256"], actual, path)
        if path in RECIPES:
            same(actual, RECIPES[path], "legacy command definitions")
    result = []
    for name, k in zip(NAMES, KEYS, strict=True):
        same(reserved[k], reservation(src, name), k)
        first = steps(root, name)[0]
        result.append(dict(**reserved[k], output="legacy-" + name, argv=first["argv"], env=first["env"]))
    return result


def commands(expected, rows, hashes, lo, hi):
    need(type(lo) is type(hi) is int and 0 < lo < hi and expected, "stage clock")
    need(type(rows) is list and len(rows) == len(expected), "stage length")
    costs = []
    prev = lo
    for step, row in zip(expected, rows, strict=True):
        times = {k: row[k] for k in ("startNs", "endNs", "peakKiB", "userUs", "systemUs")}
        need(all(type(v) is int and v >= 0 for v in times.values())
             and prev <= times["startNs"] < times["endNs"] <= hi, "command clock or resource")
        same(row, dict(**step, **times, exit=0, sha256=hashes[step["log"]]), "command")
        prev = times["endNs"]
        costs.append(times)
    return dict(intervals=costs, elapsedNs=hi-lo,
                childrenNs=sum(t["endNs"]-t["startNs"] for t in costs),
                peakChildKiB=max(t["peakKiB"] for t in costs),
                userUs=sum(t["userUs"] for t in costs), systemUs=sum(t["systemUs"] for t in costs))


def read_logs(out, recipe, hashes):
    """Parse only the bytes charged to the corresponding command."""
    logs = []
    for entry in recipe:
        data = (out / entry["log"]).read_bytes()
        same(c.digest(data), hashes[entry["log"]], "log during check")
        logs.append(data.decode("utf8"))
    return logs


def suite(text, claims, differential):
    audits = re.findall(r"^Audited (\d+) declarations and (\d+) C\+\+ proof scripts$", text, re.M)
    need(len(audits) == 1 and int(audits[0][0]) == claims > 0 and int(audits[0][1]) > 0, "audit inventory")
    for marker, target in zip(("frontend: ", "CLI passed ", "Exploration passed "), ORDINARY, strict=True):
        same([line for line in text.splitlines() if line.startswith(marker)], [target], "suite inventory")
    rows = re.findall(r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored; "
                      r"0 measured; (\d+) filtered out;", text, re.M)
    same([list(map(int, r)) for r in rows], RUST if differential else [], "test inventory")
    need("test result: FAILED" not in text, "failing Rust inventory")
    return dict(claims=claims, scripts=int(audits[0][1]), rust=RUST if differential else [])


def closure(text, expected, out, ack):
    rows = [s.split("\t") for s in text.splitlines()]
    need(rows and all(len(r) == 2 and all(r) for r in rows), "malformed import closure")
    paths = dict(rows)
    need(len(paths) == len(rows) and expected <= paths.keys(), "duplicate or missing module")
    same(paths["tests.Audit"], str(out / "tests/Audit.olean"), "shadowed audit")
    project = {m for m in paths if m == "Theseus" or m.startswith("Theseus.")}
    for m in project:
        need(all(re.fullmatch(r"[A-Za-z0-9_']+", part) for part in m.split(".")), "bad module name")
        p = ROOT / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")
        same(str((ROOT / paths[m]).resolve()), str(p), "shadowed " + m)
    same(ack.splitlines(), ["replaying tests.Audit with --fresh"], "central replay acknowledgement")
    return dict(modules=len(paths), project=len(project), scoped=len(expected), closure=key(paths))


def translated(text, sources, hashes):
    lib = [p for p in sources if p.startswith("Library/")]
    extra = {p + ".lean" for p, *_ in extra_imports()}
    same(sorted(sources), sorted([*lib, *extra]), "translation sources")
    need(lib and text.splitlines().count(f"Regenerated and checked {len(lib)} library translations") == 1,
         "library inventory")
    for p in extra:
        same(hashes[p.replace("/", "-")], sources[p], "translation " + p)
    return dict(modules=len(sources), library=len(lib), generated=key(sources))


def tutorial(logs, prefix):
    same(logs[1].strip(), str(prefix), "Lean prefix")
    need(logs[2].strip() and logs[3].splitlines().count(EXTERNAL) == 1, "tutorial dependencies or driver")
    for message, count in TUTORIAL.items():
        same(logs[4].splitlines().count(message), count, "tutorial control")
    return dict(clean=True, external=True, pythonOnUserPath=False, tutorialCallers=2, customFrame=True)


def suite_mounts(out):
    """The two full suites retain five standalone and three fixed-client checks under TMPDIR."""
    tmp = out / "tmp"

    def direct(folder):
        need(folder.resolve(strict=True) == folder and folder.is_dir(), "indirect suite folder")
        return folder

    def program(base, prefix):
        need(re.fullmatch(re.escape(prefix) + r"[a-z0-9_]+", base.name), "unexpected suite directory")
        return direct(base)

    def only(prefix):
        roots = list(tmp.glob(prefix + "*"))
        need(len(roots) == 1, "missing or duplicate " + prefix)
        return program(roots[0], prefix)

    direct(tmp)
    branch, renew = only("theseus-branch-"), only("theseus-renew-")
    folders = [branch / sub for sub in ("original", "moved")] + [renew / f"{i:03}" for i in range(3)]
    clients = {"theseus-range-clients-": "000-reverse", "theseus-borrowed-": "000", "theseus-circular-": "000"}
    for sub in tmp.glob("fixed-client-*"):
        roots = list(program(sub, "fixed-client-").iterdir())
        need(len(roots) == 1, "unexpected fixed-client outputs")
        path, = roots
        labels = [label for label in clients if path.name.startswith(label)]
        need(len(labels) == 1, "wrong or repeated fixed client")
        label, = labels
        folders.append(program(path, label) / clients.pop(label))
    need(not clients, "missing fixed-client mounts")
    mounts = {}
    for path in folders:
        direct(path)
        for name in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            mounted = path / name
            target = ROOT / name
            need(mounted.is_symlink() and os.readlink(mounted) == str(target)
                 and target.resolve(strict=True) == target, "missing or changed suite mount")
            mounts[mounted.relative_to(out).as_posix()] = ["mount", str(target),
                                                          None if name == ".lake" else digest(target)]
    return mounts


def inventory(out, name, recipe):
    """Only exact suite mounts and restricted tutorial tools may leave the stage."""
    files = {"commands.json", *(s["log"] for s in recipe)}
    folders = {"tmp", *(f"regressions-{i}" for i in range(len(recipe)))}
    if name == "translations":
        files.update(m.replace("/", "-") + ".lean" for m, *_ in extra_imports())
    if name == "central-replay":
        folders.add("tests")
    if name == "tutorial":
        folders.add("tools")
    dirs, hashes = set(), {}
    need(out.resolve(strict=True) == out, "indirect output")
    same(sorted(p.name for p in out.iterdir() if p.name != "receipt.json"), sorted(files | folders),
         "stage files")
    mounts = suite_mounts(out) if name in ("ordinary", "differential") else {}
    for p in out.rglob("*"):
        rel = p.relative_to(out).as_posix()
        if rel in mounts:
            hashes[rel] = mounts[rel]
        elif rel.startswith("tools/"):
            target = shutil.which(p.name, path=recipe[0]["env"]["PATH"])
            need(p.parent == out / "tools" and p.name in TOOLS and target and p.is_symlink()
                 and os.readlink(p) == target, "wrong tutorial tool")
            hashes[rel] = [target, digest(p.resolve(strict=True))]
        elif p.is_dir():
            need(not p.is_symlink(), "indirect scratch")
            dirs.add(rel)
        elif rel != "receipt.json":
            need(p.is_file() and not p.is_symlink() and p.stat().st_nlink == 1, "aliased file")
            hashes[rel] = digest(p)
    need(mounts.keys() <= hashes.keys(), "incomplete suite mounts")
    need(files <= hashes.keys() and folders <= dirs, "missing files or scratch directories")
    if name == "tutorial":
        path = recipe[-1]["env"]["PATH"]
        need(all("tools/" + s in hashes for s in TOOLS) and shutil.which("printenv", path=path)
             and not any(shutil.which(s, path=path) for s in ("python", "python3")), "tutorial PATH")
    return hashes, key([sorted(dirs), hashes])


def outcome(name, logs, hashes, src, out):
    if name == "translations":
        folder = ROOT / "Theseus"
        generated = {}
        paths = {p for p in src["files"] if p.startswith("Theseus/") and p.endswith(".lean")}
        same(sorted(p.relative_to(ROOT).as_posix() for p in folder.rglob("*.lean")),
             sorted(paths), "translation source inventory")
        for rel in sorted(paths):
            p = ROOT / rel
            need(p.resolve(strict=True) == p and p.is_file(), "indirect source")
            raw = p.read_bytes()
            pin = src["files"][rel]["sha256"]
            same(c.digest(raw), pin, "translation input")
            if "-- Generated by theseus import" in raw.decode("utf8").splitlines()[:5]:
                generated[p.relative_to(folder).as_posix()] = pin
        return translated(logs[0], generated, hashes)
    if name == "tutorial":
        return tutorial(logs, b.prefix())
    if name in ("ordinary", "differential"):
        audit = ROOT / "tests/Audit.lean"
        same(digest(audit), src["files"]["tests/Audit.lean"]["sha256"], "audit claims")
        n = len(set(re.findall(r"^#print axioms (\S+)", audit.read_text(), re.M)))
        if name == "differential":
            need(logs[1].splitlines().count(COVERAGE) == 1, "differential trace table")
        return suite(logs[0], n, name == "differential")
    if name == "central-replay":
        expected = {p[:-5].replace("/", ".") for p in src["files"] if p.endswith(".lean")
                    and p.startswith(("Theseus/Framework/", "Theseus/Applications/"))}
        expected.add("Theseus.Framework")
        summary = closure(logs[1], expected, out, logs[2])
        with (out / "tests/Audit.olean").open("rb") as f:
            need(f.read(16).startswith(b"olean\x04\x014.37.1\0"), "audit object")
        return dict(**summary, rootSha256=hashes["tests/Audit.olean"])
    need(name == "synthetic-replay" and logs[0].splitlines().count(SMOKE) == 1, "synthetic control")
    return dict(synthetic=True, cases=2)


def supervisor(root, src, job, review, current, lo, hi):
    """Reconstruct receipt from raw records and a previous authenticated b1_current_build.check verdict."""
    name = job["output"].removeprefix("legacy-")
    same([job["keys"], job["output"]], [["legacy/" + name], "legacy-" + name], "stage owner")
    need(name in NAMES and re.fullmatch("[0-9a-f]{64}", review), "stage or review")
    need(re.fullmatch("[0-9a-f]{64}", current["observation"]), "build observation")
    same(current["command"], key(b.bind(root, src, b.reservation(src))), "current build identity")
    need(current["schema"] == b.SCHEMA and current["status"] == "checked-observations"
         and type(current["endNs"]) is int and current["endNs"] <= lo, "build boundary")
    same([current[k] for k in ("revision", "tree", "review")], [src["commit"], src["tree"], review], "build source")
    same(digest(root / b.OUTPUT / "theseus"), current["result"]["cli_sha256"], "current CLI")
    same(digest(ROOT / b.CLI), current["result"]["cli_sha256"], "checkout CLI")
    recipe, out = steps(root, name), root / job["output"]
    same([job["argv"], job["env"]], [recipe[0]["argv"], recipe[0]["env"]], "stage anchor")
    hashes, contents = inventory(out, name, recipe)
    rows = c.read(out / "commands.json", hashes["commands.json"])
    costs = commands(recipe, rows, hashes, lo, hi)
    logs = read_logs(out, recipe, hashes)
    result = outcome(name, logs, hashes, src, out)
    return dict(schema=SCHEMA, command=key(job), review=review, revision=src["commit"], tree=src["tree"],
                stage=name, cwd=str(ROOT), build=current["observation"], startNs=lo, endNs=hi, exit=0,
                commands=hashes["commands.json"], artifacts=contents, costs=costs, result=result)


def check(root, src, job, review, before, current):
    """Read-only. The caller authenticates before, review and the build verdict independently."""
    owner, = job["keys"]
    need(owner in KEYS, "unsupported root")
    specs = {b.KEY: b.reservation(src)}
    specs.update(("legacy/" + name, reservation(src, name)) for name in NAMES)
    same(job, jobs(root, src, specs)[KEYS.index(owner)], "public stage descriptor")
    path = root / job["output"] / "receipt.json"
    receipt = c.read(path, before["sha256"])
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "sealed row")
    need(path.stat().st_nlink == 1, "receipt alias")
    same(receipt, supervisor(root, src, job, review, current, lo, hi), "public stage evidence")
    same(digest(path), before["sha256"], "receipt during check")
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                revision=src["commit"], tree=src["tree"], review=review, command=key(job),
                observation=before["sha256"], endNs=hi, stage=receipt["stage"], result=receipt["result"],
                costs=receipt["costs"])
