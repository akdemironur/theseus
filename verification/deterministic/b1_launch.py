"""Two data-only B1 descriptors. No checkout, process, historical observation or credit."""
import hashlib
import json
import os
from pathlib import Path
import re

import b1_coverage as c
import b1_current_build as build
import b1_panel as panel
import b1_publicroots as public
from b1_coverage import key, need
from b1_current_build import same, digest

ROOT = public.ROOT
SELF = c.BASE + "b1_launch.py"
SCHEMA = "theseus.b1-launch-build/1"
NAMES = ("pins", "launch-build")
KEYS = ["legacy/" + s for s in NAMES]
EXPORTS = {
    "launch": ("8772193d19f1f150ca49e62bc7a63001c370762a", "7716ae9739a6b70f55f986ab6747018e0e2a593e"),
    "v1": ("d7a1194da5dec3295ec9a7f1ae61db2e4f43ed63", "707733272d87a9ba87d46b5afd7d37fb3e5bd77d"),
    "v2": ("0b2d9377ab65facc1f657feb02f921f6bc5116d6", "299b38fc18dbded03c0e721a57a87a055464ab0e"),
}
VENDOR = "third_party/ring-span-lite"
PINS = ["fuzz/Cargo.lock", "lake-manifest.json", "lean-toolchain", VENDOR + "/SHA256SUMS"]
PLAN = "scripts/framework_accept_plan.py"
MANIFEST = "verification/draws.tsv"


def projects(root):
    return [ROOT, *(root / "legacy-inputs" / name for name in EXPORTS)]


def steps(root, name):
    need(name in NAMES, "unexpected launch stage")
    out = root / ("legacy-" + name)
    locations = projects(root)
    if name == "pins":
        calls = [(["sha256sum", "-c", "--quiet", "SHA256SUMS"], p / VENDOR) for p in locations]
        calls.append((["git", "diff", "--check"], ROOT))
    else:
        calls = [(list(cmd), locations[1]) for cmd in build.COMMANDS]
    # Same clean command environment as the public roots, before any THESEUS is available.
    base = build.environment()
    for k in ("PATH", "HOME", "RUSTUP_HOME", "ELAN_HOME", "CARGO_HOME"):
        base.pop(k, None)
        if k in os.environ:
            base[k] = os.environ[k]
    return [dict(argv=cmd, cwd=str(cwd), log=f"{i:03}.log",
                 env=dict(base, TMPDIR=str(out / "tmp"), EPHYRA_REGRESSIONS_DIR=str(out / f"regressions-{i}")))
            for i, (cmd, cwd) in enumerate(calls)]


def reservation(src, name):
    need(name in NAMES, "reservation")
    identity = key([c.policies()[0]["plan_sha256"], name])
    spec = dict(policy=identity, lane="serial", revision=src["commit"])
    return dict(keys=["legacy/" + name], lane="serial", revision=src["commit"], condition=None, policy=key([spec]))


def bind(root, src, name):
    first = steps(root, name)[0]
    return dict(**reservation(src, name), output="legacy-" + name, argv=first["argv"], env=first["env"])


def sources(root, src):
    need(Path.cwd() == ROOT and Path(__file__).resolve() == ROOT / SELF, "installed launch resolver")
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(ROOT)
         and not any(ch in str(root) for ch in ":\r\n\\"), "external root")
    policy = c.policies()[0]
    same([policy["canonical"], policy["pins"]], [EXPORTS["launch"][0], PINS], "launch policy")
    for rel in [SELF, build.SELF, public.SELF, panel.SELF, c.BASE + "baseline-policy.json", *PINS, *public.RECIPES]:
        value = digest(ROOT / rel)
        same(src["files"][rel]["sha256"], value, rel)
        if rel in public.RECIPES:
            same(value, public.RECIPES[rel], "legacy recipe")


def jobs(root, src, reserved):
    sources(root, src)
    same(reserved[build.KEY], build.reservation(src), "current build")
    result = []
    for name, k in zip(NAMES, KEYS, strict=True):
        same(reserved[k], reservation(src, name), k)
        result.append(bind(root, src, name))
    return result


def archive(folder, expected):
    """Match Tree.snapshot(sources=True) for regular archive exports. Retain panel's other digest."""
    files = panel.source_map(folder)
    need(files and not (folder / ".git").exists() and not (folder / "fuzz/target").exists(), "archive only")
    h = hashlib.sha256()
    # os.walk sorts directory names and processes each directory's own files before its children.
    for rel in sorted(files, key=lambda x: (Path(x).parts[:-1], Path(x).name)):
        mode = (folder / rel).lstat().st_mode
        h.update(json.dumps([rel, mode, files[rel]]).encode() + b"\n")
    same(h.hexdigest(), expected, "canonical source export and modes")
    return files


def packages(folder, pins):
    entries = c.read(folder / "lake-manifest.json", pins["lake-manifest.json"])
    items = entries["packages"]
    same([entries["packagesDir"], len(items), {p["name"]: p["rev"] for p in items}],
         [".lake/packages", len(build.PINS), build.PINS], "package pins")
    same((folder / "lean-toolchain").read_text().strip(), build.LEAN, "toolchain")
    base = folder / ".lake/packages"
    roots = {}
    for p in items:
        top = base / p["name"]
        path = top / (p["subDir"] or "")
        need(path.is_relative_to(top) and path.resolve(strict=True) == path and path.is_dir(), "package location")
        roots[p["name"]] = path
    return roots


def external(root, src, review, seals, lo):
    """Require supervisor statements supplied independently of both job output trees.

    The caller must authenticate archive/ancestry, offline checkout and frozen inventory checks.
    Only aggregate manifest evidence is part of this API. There is no input enumeration here.
    """
    need(re.fullmatch("[a-f0-9]{64}", review) and type(lo) is int and lo > 0, "review or time")
    end = seals["endNs"]
    need(type(end) is int and 0 < end <= lo, "preparation barrier")
    exports = c.policies()[0]["preservation"]["exported_sources"]
    pins = {p: src["files"][p]["sha256"] for p in PINS}
    for p in projects(root):
        same({f: digest(p / f) for f in PINS}, pins, "cross-project pins")
        same(len((p / VENDOR / "SHA256SUMS").read_text().splitlines()), 2, "vendor list")
    proofs = []
    for (name, (revision, tree)), content in zip(EXPORTS.items(), exports, strict=True):
        tar = seals["exports"][len(proofs)]["archive"]
        need(re.fullmatch("[a-f0-9]{64}", tar), "archive digest")
        proofs.append(dict(name=name, revision=revision, tree=tree, ancestor=True,
                           archive=tar, sourceSha256=content))
    need(len({r["archive"] for r in proofs}) == len(proofs), "repeated archive")
    need(re.fullmatch("[a-f0-9]{64}", src["files"][MANIFEST]["sha256"]), "manifest pin")
    inventory = dict(reader=public.RECIPES[PLAN], path=MANIFEST, sha256=src["files"][MANIFEST]["sha256"],
                     familyAndStructurePairs=138, distinctSources=308,
                     familyAndCohortCountsChecked=True, frozen_inputs=309)
    same(seals, dict(schema=SCHEMA + "/preflight", root=str(root), revision=src["commit"],
                     tree=src["tree"], review=review, endNs=end, exports=proofs, pins=pins,
                     cleanOfflineDependencies=build.PINS, allFourPristine=True, inventory=inventory),
         "authenticated preparation")
    folder = projects(root)[1]
    files = archive(folder, exports[0])
    return folder, files, packages(folder, pins)


def prepare(root, src, job, review, seals, previous, lo):
    sources(root, src)
    owner, = job["keys"]
    need(owner in KEYS, "launch owner")
    name = NAMES[KEYS.index(owner)]
    same(job, bind(root, src, name), "command identity")
    folder, files, deps = external(root, src, review, seals, lo)
    if name == "pins":
        need(previous is None, "unexpected predecessor")
    else:
        # previous must be the independently authenticated pins verdict, never a job field.
        wanted = dict(schema=SCHEMA, status="checked-observations", acceptance=False, key=KEYS[0],
                      revision=src["commit"], tree=src["tree"], review=review, seals=key(seals),
                      command=key(bind(root, src, "pins")), sources=key(files), newBodyCredits=0,
                      result=dict(frozen_inputs=seals["inventory"]["frozen_inputs"]))
        same({k: previous[k] for k in wanted}, wanted, "pins prerequisite")
        need(type(previous["endNs"]) is int and seals["endNs"] < previous["endNs"] <= lo
             and re.fullmatch("[a-f0-9]{64}", previous["observation"]), "pins barrier")
        pin = root / "legacy-pins/receipt.json"
        checked = c.read(pin, previous["observation"])
        need(pin.stat().st_nlink == 1, "pins receipt alias")
        same(previous, dict(**checked, observation=previous["observation"], status="checked-observations",
                            acceptance=False, newBodyCredits=0), "pins verdict")
    return name, folder, files, deps


def dispatch(root, src, job, review, seals, previous, lo):
    """Pre-execution only. Supply these descriptions to the external supervisor."""
    name, folder, _, deps = prepare(root, src, job, review, seals, previous, lo)
    need(not os.path.lexists(root / job["output"]), "existing stage")
    need(not os.path.lexists(folder / ".lake/build") and not any(folder.rglob("*.olean"))
         and not any(any((folder / ".lake/packages" / n).rglob(".lake")) for n in deps),
         "existing canonical products")
    return steps(root, name)


def inventory(out, name, recipe):
    need(out.resolve(strict=True) == out and out.is_dir(), "direct output")
    dirs = {"tmp", *(f"regressions-{i}" for i in range(len(recipe)))}
    files = {"commands.json", *(row["log"] for row in recipe)}
    if name == "launch-build":
        files.add("theseus")
    same(sorted(p.name for p in out.iterdir() if p.name != "receipt.json"), sorted(files | dirs), "output entries")
    actual, hashes = set(), {}
    for p in out.rglob("*"):
        rel = p.relative_to(out).as_posix()
        need(not p.is_symlink(), "stage link")
        if p.is_dir():
            actual.add(rel)
        else:
            need(p.is_file() and p.stat().st_nlink == 1, "stage alias or special")
            if rel != "receipt.json":
                hashes[rel] = digest(p)
    need(files <= hashes.keys() and dirs <= actual and "receipt.json" not in actual, "stage layout")
    return hashes, key([sorted(actual), hashes])


def artifacts(out, folder, files, deps, hashes):
    exe, copy = folder / build.CLI, out / "theseus"
    need(os.access(exe, os.X_OK) and os.access(copy, os.X_OK) and not copy.samefile(exe), "executable copy")
    cli = digest(exe)
    same(cli, hashes["theseus"], "copied CLI")
    version = digest(folder / build.snap.VERSION)
    same(files[build.snap.VERSION], version, "checked version list")
    library = build.objects(folder / panel.LIB, files)
    required = {str(Path(f).with_suffix(".olean")) for f in files if f.endswith(".lean")
                and (f.startswith("Theseus/") or f in {"Main.lean", "Theseus.lean"})}
    need(required and required <= library.keys(), "incomplete canonical objects")
    return dict(result=dict(cli_sha256=cli, version_sha256=version), cli=cli, objects=key(library),
                dependencyObjects={n: key(build.objects(p / panel.LIB)) for n, p in deps.items()})


def supervisor(root, src, job, review, seals, previous, lo, hi):
    name, folder, files, deps = prepare(root, src, job, review, seals, previous, lo)
    out, recipe = root / job["output"], steps(root, name)
    hashes, contents = inventory(out, name, recipe)
    costs = public.commands(recipe, c.read(out / "commands.json", hashes["commands.json"]), hashes, lo, hi)
    logs = public.read_logs(out, recipe, hashes)
    need(not logs[-1], "nonempty quiet check")
    if name == "pins":
        need(not any(logs), "pin diagnostic")
        result = dict(result=dict(frozen_inputs=seals["inventory"]["frozen_inputs"]))
    else:
        result = artifacts(out, folder, files, deps, hashes)
    return dict(schema=SCHEMA, key=job["keys"][0], revision=src["commit"], tree=src["tree"], review=review,
                command=key(job), commands=hashes["commands.json"], artifacts=contents, seals=key(seals),
                previous=None if previous is None else previous["observation"], startNs=lo, endNs=hi, exit=0,
                canonical=EXPORTS["launch"][0], canonicalTree=EXPORTS["launch"][1], project=str(folder),
                sources=key(files), costs=costs, **result)


def check(root, src, job, review, before, seals, previous):
    """Reconstruct under authenticated run, preparation and prerequisite records."""
    lo, hi = before["startNs"], before["endNs"]
    expected = supervisor(root, src, job, review, seals, previous, lo, hi)
    path = root / job["output"] / "receipt.json"
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "stage seal")
    same(c.read(path, before["sha256"]), expected, "reconstructed observations")
    need(path.stat().st_nlink == 1, "aliased receipt")
    same(digest(path), before["sha256"], "receipt drift")
    return dict(**expected, status="checked-observations", newBodyCredits=0,
                acceptance=False, observation=before["sha256"])


def barrier(launch, current, current_before):
    """Require these authenticated verdicts in addition to legacyprice's finish-time check."""
    same([launch["schema"], launch["key"], current["schema"]], [SCHEMA, KEYS[1], build.SCHEMA], "build stages")
    for k in ["revision", "tree", "review"]:
        same(launch[k], current[k], "build handoff")
    for stage in (launch, current):
        need(stage["status"] == "checked-observations" and stage["acceptance"] is False, "unchecked build")
    start = current_before["startNs"]
    same(current_before, dict(command=current["command"], startNs=start, endNs=current["endNs"],
                              exit=0, sha256=current["observation"]), "current build predecessor")
    need(type(launch["endNs"]) is type(start) is type(current["endNs"]) is int
         and 0 < launch["endNs"] <= start < current["endNs"], "overlapping builds")
