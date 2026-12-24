"""Describe and check legacy/current-build. No launch, Git or registry query."""
from hashlib import file_digest, sha256
import os
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as coverage
import b1_snapshot as snap
from b1_coverage import key, need

KEY = "legacy/current-build"
OUTPUT = "current-build"
SELF = "verification/deterministic/b1_current_build.py"
SCHEMA = "theseus.b1-current-build/1"
CLI = ".lake/build/bin/theseus"
LEAN = "leanprover/lean4:v4.37.1"
PINS = {"iris": "2875e0dfa76ed81e71d0df8cdd04973b96c711b1",
        "batteries": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
        "Qq": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e"}
READERS = [SELF, snap.SELF, "verification/deterministic/b1_registry.py",
           "scripts/framework_accept.py", "scripts/framework_accept_plan.py"]
COMMANDS = [["lake", "--no-cache", "build", "Iris"], ["lake", "--no-cache", "build", "theseus", "Theseus"],
            ["sha256sum", "-c", "--quiet", snap.VERSION]]


def same(actual, expected, label):
    need(coverage.encode(actual) == coverage.encode(expected), "changed " + label)


def digest(path):
    need(path.resolve(strict=True) == path and path.is_file(), "indirect file " + str(path))
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def canonical_digest(value):
    return sha256(snap.encoded(value)).hexdigest()


def prefix():
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).resolve(strict=True)
    return elan / "toolchains" / LEAN.replace("/", "--").replace(":", "---")


def environment():
    # Supply the legacy environment whitelist from a pinned toolchain.
    tool = prefix()
    return dict(PATH=f"{tool}/bin:/usr/bin:/bin", HOME=str(Path.home()), ELAN_HOME=str(tool.parent.parent),
                LC_ALL="C.UTF-8", TZ="UTC", PYTHONDONTWRITEBYTECODE="1",
                CARGO_BUILD_JOBS="1", CARGO_NET_OFFLINE="true", CARGO_INCREMENTAL="0",
                CXX="g++", CLANGXX="clang++-22", LEAN_NUM_THREADS="1", GIT_CONFIG_NOSYSTEM="1",
                GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")


def steps(folder):
    """The scheduler runs these three descriptors serially with merged raw streams."""
    base = environment()
    return [dict(argv=list(argv), cwd=str(snap.ROOT), log=f"{i:03}.log",
                 env=dict(base, TMPDIR=str(folder / "tmp"),
                          EPHYRA_REGRESSIONS_DIR=str(folder / f"regressions-{i}")))
            for i, argv in enumerate(COMMANDS)]


def reservation(src):
    launch = coverage.policies()[0]
    item = dict(policy=key([launch["plan_sha256"], "current-build"]), lane="serial", revision=src["commit"])
    return dict(keys=[KEY], lane="serial", revision=src["commit"], condition=None, policy=key([item]))


def bind(root, src, reserved, fresh=False):
    need(Path.cwd() == snap.ROOT and Path(__file__).absolute() == snap.ROOT / SELF, "wrong build reader")
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(snap.ROOT)
         and not any(ch in str(root) for ch in ":\r\n\\"), "external build directory")
    same(reserved, reservation(src), "current build reservation")
    for name in READERS + ["lean-toolchain", "lakefile.toml", "lake-manifest.json", snap.VERSION]:
        same(digest(snap.ROOT / name), src["files"][name]["sha256"], name)
    same((snap.ROOT / "lean-toolchain").read_text().strip(), LEAN, "toolchain")
    out = root / OUTPUT
    need(not fresh or not os.path.lexists(out), "reused current-build output")
    main = steps(out)[1]
    return dict(**reserved, argv=main["argv"], env=main["env"], output=OUTPUT)


def source_inputs(folder, src):
    """Reconstruct both roster encodings without calling the snapshot producer."""
    permissions = {}
    files = src["files"]
    for path, row in files.items():
        p = snap.ROOT / path
        need(p.resolve(strict=True) == p and p.is_relative_to(snap.ROOT), "indirect input " + path)
        data, mode = snap.regular(p, row["bytes"])
        execute = bool(mode & 0o100) if row["mode"] == "100755" else not mode & 0o111
        need(row["mode"] in ("100644", "100755") and execute and not mode & 0o7000
             and len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"], "input " + path)
        permissions[path] = format(mode, "04o")
    checks = snap.check_sources(files, (snap.ROOT / snap.VERSION).read_bytes())
    plan = dict(schema=snap.SCHEMA, kind="git-objects", source=src, count=len(files), checks=checks,
                sourceSha256=canonical_digest(src))
    pristine = dict(plan, kind="prebuild-disk", permissions=permissions)
    same(digest(folder / "prebuild.json"), canonical_digest(pristine), "prebuild disk receipt")
    return dict(planSha256=canonical_digest(plan), prebuildSha256=canonical_digest(pristine))


def dependency_roots():
    path = snap.ROOT / "lake-manifest.json"
    manifest = coverage.read(path, digest(path))
    entries = manifest["packages"]
    same([manifest["packagesDir"], len(entries), {p["name"]: p["rev"] for p in entries}],
         [".lake/packages", len(PINS), PINS], "pinned dependencies")
    base = snap.ROOT / ".lake/packages"
    roots = {}
    for p in entries:
        folder = base / p["name"] / (p["subDir"] or "")
        need(folder.resolve(strict=True) == folder and folder.is_relative_to(base) and folder.is_dir(),
             "dependency root")
        roots[p["name"]] = folder
    return roots


def tools():
    binary = prefix() / "bin"
    paths = [Path(sys.executable).resolve(), binary / "lake", binary / "lean"]
    need(all(os.access(p, os.X_OK) for p in paths), "missing tools")
    return {str(p): digest(p) for p in paths}


def inputs(folder, src):
    dependency_roots()
    checksum = shutil.which("sha256sum", path=environment()["PATH"])
    need(checksum is not None, "missing checksum tool")
    return dict(**source_inputs(folder, src), dependencies=PINS, tools=tools(),
                checksumTool={checksum: digest(Path(checksum))})


def preflight(folder, src):
    """Observe immediately before the first build. Only the supervisor calls this."""
    result = inputs(folder, src)
    root = snap.ROOT
    need(not os.path.lexists(root / ".lake/build") and not os.path.lexists(root / "fuzz/target")
         and not any(root.rglob("*.olean")), "existing build products")
    for name in PINS:
        need(not any((root / ".lake/packages" / name).rglob(".lake")), "prebuilt dependency " + name)
    return dict(**result, preexistingProducts=[])


def objects(lib, files=None):
    need(lib.resolve(strict=True) == lib and lib.is_dir(), "missing library " + str(lib))
    rows = {}
    for path in lib.rglob("*"):
        need(not path.is_symlink(), "indirect library member " + str(path))
        if path.is_dir():
            continue
        need(path.is_file(), "special library member")
        if ".olean" in path.suffixes or path.suffix in {".ir", ".trace", ".so"}:
            name = path.relative_to(lib).as_posix()
            if ".olean" in path.suffixes and files is not None:
                need(name.split(".olean", 1)[0] + ".lean" in files, "untracked project module " + name)
            if path.suffix == ".olean":
                with path.open("rb") as stream:
                    head = stream.read(16)
                need(head.startswith(b"olean\x04\x014.37.1\0"), "object " + name)
            rows[name] = digest(path)
    need(any(n.endswith(".olean") for n in rows), "empty library")
    return rows


def artifacts(folder, src):
    """Registry builds hash sorted JSON with a trailing LF, unlike coverage.key."""
    root = snap.ROOT
    files = src["files"]
    rows = objects(root / ".lake/build/lib/lean", files)
    required = {str(Path(f).with_suffix(".olean")) for f in files if f.endswith(".lean")
                and (f.startswith("Theseus/") or f in {"Main.lean", "Theseus.lean"})}
    need(required <= rows.keys(), "incomplete project objects")
    external = {}
    for name, path in dependency_roots().items():
        artifacts = objects(path / ".lake/build/lib/lean")
        external[name] = dict(count=len(artifacts), sha256=canonical_digest(artifacts))
    cli, pin = root / CLI, folder / "theseus"
    need(os.access(cli, os.X_OK) and os.access(pin, os.X_OK) and pin.stat().st_nlink == 1
         and not pin.samefile(cli), "missing executable copy")
    sha = digest(cli)
    same(digest(pin), sha, "CLI copy")
    build = dict(tools={**tools(), str(cli): sha}, projectObjects=len(rows), objectsSha256=canonical_digest(rows))
    result = dict(cli_sha256=sha, version_sha256=files[snap.VERSION]["sha256"])
    return dict(result=result, build=build, dependencyObjects=external)


def raw_records(folder, start, end):
    expected = steps(folder)
    logs = [s["log"] for s in expected]
    dirs = ["tmp", *(f"regressions-{i}" for i in range(len(expected)))]
    same(sorted(p.name for p in folder.iterdir() if p.name != "receipt.json"),
         sorted([*logs, *dirs, "prebuild.json", "commands.json", "theseus"]), "stage inventory")
    scratch = {}
    for d in dirs:
        base = folder / d
        need(base.resolve(strict=True) == base and base.is_dir(), "stage directory")
        for p in base.rglob("*"):
            need(not p.is_symlink() and (p.is_dir() or p.is_file()), "indirect scratch")
            scratch[str(p.relative_to(folder))] = None if p.is_dir() else digest(p)
    path = folder / "commands.json"
    commands = digest(path)
    rows = coverage.read(path, commands)
    need(isinstance(rows, list) and len(rows) == len(expected), "build command count")
    previous = start
    for step, row in zip(expected, rows, strict=True):
        lo, hi, peak = row["startNs"], row["endNs"], row["peakKiB"]
        need(type(lo) is type(hi) is type(peak) is int and previous <= lo < hi <= end and peak >= 0,
             "command interval or RSS")
        log = folder / step["log"]
        same(row, dict(**step, startNs=lo, endNs=hi, peakKiB=peak, exit=0, sha256=digest(log)), "build command")
        need(log.stat().st_nlink == 1, "aliased log")
        previous = hi
    need((folder / logs[-1]).stat().st_size == 0, "version check diagnostics")
    return dict(commands=commands, scratch=key(scratch))


def supervisor(folder, src, job, review, lo, hi, start, end, observed):
    """Fields to seal after the last command and executable copy."""
    need(re.fullmatch("[0-9a-f]{64}", review) and all(type(i) is int for i in (lo, hi, start, end))
         and 0 < lo <= start < end < hi, "current build interval")
    return dict(schema=SCHEMA, command=key(job), review=review, revision=src["commit"], tree=src["tree"],
                cwd=str(snap.ROOT), startNs=lo, endNs=hi, exit=0,
                preflight=dict(startNs=start, endNs=end, inputs=observed),
                **raw_records(folder, end, hi), **artifacts(folder, src))


def barrier(verdict, registry):
    """Only call with the already authenticated registry receipt."""
    same([registry["revision"], registry["tree"], registry["planSha256"], registry["context"]["build"]],
         [verdict["revision"], verdict["tree"], verdict["planSha256"], verdict["build"]], "registry build")
    need(type(registry["start"]) is int and verdict["endNs"] <= registry["start"], "build before registry")


def check(root, src, job, review_pin, before, registry=None):
    """Read a supervisor-authenticated predecessor row, including its raw receipt pin."""
    same(job, bind(root, src, reservation(src)), "approved job")
    folder = root / OUTPUT
    path = folder / "receipt.json"
    receipt = coverage.read(path, before["sha256"])
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "build predecessor")
    observed = dict(**inputs(folder, src), preexistingProducts=[])
    stage = receipt["preflight"]
    same(receipt, supervisor(folder, src, job, review_pin, lo, hi, stage["startNs"], stage["endNs"], observed),
         "current build receipt")
    same(digest(path), before["sha256"], "receipt during check")
    verdict = dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                   revision=src["commit"], tree=src["tree"], review=review_pin, command=key(job),
                   observation=before["sha256"], endNs=hi, planSha256=observed["planSha256"],
                   prebuildSha256=observed["prebuildSha256"],
                   build=receipt["build"], result=receipt["result"], dependencyObjects=receipt["dependencyObjects"])
    if registry is not None:
        barrier(verdict, registry)
    return verdict
