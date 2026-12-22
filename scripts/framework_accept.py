"""Serial reproduction on a clean checkout with independent launch, v1 and v2 exports."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import subprocess
import sys
import tarfile
import signal
from time import monotonic, time

import framework_accept_history as history
import framework_accept_plan as plan
import framework_accept_round1 as round1
import framework_accept_round2 as round2
import framework_accept_round3 as round3

BASE = "509b0b64bfcbb5d89ede1c4fb648d653248736f8"
TREE = "22b1cf302356ee7ea97efd9080e114b6f3c3c0e7"
EXPORTS = (("launch", BASE, TREE, "archive"),
           ("v1", history.REVISION, history.TREE, "v1_archive"),
           ("v2", plan.REVISION_V2, plan.TREE_V2, "v2_archive"))
TOOLS = {"lean": "6be762c4573d467cf3159beda61a8e74cc269a36", "lake": "4.37.1",
         "rustc": "1.100.1", "cargo": "1.100.1", "python3": "3.14.4", "g++": "15.2.0",
         "clang++-22": "22.1.2", "git": "git version", "rustfmt": "rustfmt", "cargo-clippy": "clippy"}
PINS = {"iris": "2875e0dfa76ed81e71d0df8cdd04973b96c711b1",
        "batteries": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
        "Qq": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e"}
DRIVERS = ("scripts/framework_accept.py", "scripts/framework_accept_plan.py",
           "scripts/framework_accept_history.py", "scripts/framework_accept_round1.py",
           "scripts/framework_accept_round2.py", "scripts/framework_transfer_report.py",
           "scripts/framework_accept_round3.py", *round3.READERS,
           "scripts/framework_transfer_table.py",
           "scripts/framework_vc_inventory.py",
           *history.READERS, *round1.READERS, *round2.READERS, *plan.DISPOSAL_READERS)
# E.groups reserves root module names. The transfer readers enumerate
# oracle sources and provider directories, including any extra entries.
DISCOVERED = ("*.lean", f"{history.ROUND}/*/oracle.py", f"{history.ROUND}/assisted/**/*",
              *round2.DISCOVERED, *round3.DISCOVERED)
HERE = Path(__file__).resolve().parents[1]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def compare_reader_inputs(project, src):
    def inventory(root):
        return {str(p.relative_to(root)) for pattern in DISCOVERED for p in root.glob(pattern)}

    local, expected = inventory(project), inventory(src)
    check(local == expected, f"reader inventory drift: {sorted(local ^ expected)}")
    for rel in sorted(set(DRIVERS) | expected):
        a, b = project / rel, src / rel
        check(all(p.resolve() == p and not p.is_symlink() for p in (a, b)), f"indirect reader input {rel}")
        if rel not in DRIVERS and b.is_dir():
            check(a.is_dir(), f"wrong reader directory {rel}")
        else:
            check(a.is_file() and b.is_file() and digest(a) == digest(b), f"uncommitted reader input {rel}")


def validate_readers(src):
    check(history.PROJECT == history.E.ROOT == history.E.M.ROOT == HERE,
          "unexpected evaluator root, unset THESEUS_PROJECT")
    for rel in DRIVERS:
        if not rel.startswith("scripts/") or not rel.endswith(".py"):
            continue
        module = sys.modules[__name__ if rel == "scripts/framework_accept.py" else Path(rel).stem]
        check(Path(module.__file__).absolute() == HERE / rel, f"unexpected reader origin {rel}")
    compare_reader_inputs(HERE, src)


def write(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def read(path):
    def unique(pairs):
        result = dict(pairs)
        check(len(result) == len(pairs), f"duplicate JSON key in {path}")
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def environment():
    # Preserve installed toolchains and source registries, never target directories,
    # project paths, package overrides, regression settings or compiler flags.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "RUSTUP_HOME", "ELAN_HOME", "CARGO_HOME")
           if k in os.environ}
    env.update(LC_ALL="C.UTF-8", TZ="UTC", PYTHONDONTWRITEBYTECODE="1",
               CARGO_BUILD_JOBS="1", CARGO_NET_OFFLINE="true", CARGO_INCREMENTAL="0",
               CXX="g++", CLANGXX="clang++-22", LEAN_NUM_THREADS="1",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    return env


def command(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, env=environment(), text=True, timeout=180).strip()


def git(cwd, *args):
    return command(cwd, "git", *args)


def identity(src):
    versions = {k: command(src, k, "--version") for k in TOOLS}
    for k, expected in TOOLS.items():
        check(expected in versions[k], f"wrong {k} version: {versions[k]}")
    check(platform.system() == "Linux" and platform.machine() == "x86_64"
          and "x86_64-pc-linux-gnu" in versions["clang++-22"], "expected x86-64 Linux")
    return dict(versions=versions, env=environment(), kernel=platform.release(),
                stack=list(resource.getrlimit(resource.RLIMIT_STACK)), cores=os.cpu_count(),
                mem_bytes=os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"))


class Tree:
    """Reuse hashes only for unchanged files during this process. Never persist that cache."""
    def __init__(self):
        self.cache = {}

    def snapshot(self, root, *, sources=False):
        check(root.is_dir() and not root.is_symlink(), f"missing or indirect tree {root}")
        h = hashlib.sha256()
        count = size = 0
        for location, dirs, files in os.walk(root, onerror=self.failed):
            directory = Path(location)
            rel = directory.relative_to(root)
            for d in sorted(list(dirs)):
                if d == ".git" and (rel == Path(".") or rel.parent == Path(".lake/packages")):
                    dirs.remove(d)
                elif sources and rel / d in (Path(".lake"), Path("fuzz/target")):
                    dirs.remove(d)
                elif (directory / d).is_symlink():
                    dirs.remove(d)
                    files.append(d)
            dirs.sort()
            for name in sorted(files):
                f = directory / name
                stat = f.lstat()
                key = (stat.st_ino, stat.st_dev, stat.st_mode, stat.st_size, stat.st_mtime_ns,
                       stat.st_ctime_ns)
                if f.is_symlink():
                    value = "link:" + os.readlink(f)
                else:
                    check(f.is_file(), f"unexpected special file {f}")
                    if key not in self.cache:
                        self.cache[key] = digest(f)
                    value = self.cache[key]
                h.update(json.dumps([str(rel / name), stat.st_mode, value]).encode() + b"\n")
                size += stat.st_size
                count += 1
        check(count, f"empty tree {root}")
        return dict(sha256=h.hexdigest(), files=count, bytes=size)

    @staticmethod
    def failed(exc):
        raise exc


def clone(parent, source, dest, commit):
    git(parent, "clone", "--quiet", "--no-hardlinks", "--no-checkout", str(source), str(dest))
    git(dest, "checkout", "--quiet", "--detach", commit)
    check(git(dest, "rev-parse", "HEAD") == commit and
          not git(dest, "status", "--porcelain", "--ignored", "--untracked-files=all"),
          f"dirty clone or wrong commit {dest}")


def packages(src, cache=None):
    manifest = read(src / "lake-manifest.json")
    entries = manifest["packages"]
    check(len(entries) == len(PINS) and {p["name"]: p["rev"] for p in entries} == PINS,
          f"dependency pins changed in {src}")
    check((src / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
          f"wrong Lean toolchain in {src}")
    if cache is not None:
        (src / ".lake/packages").mkdir(parents=True)
    for package in entries:
        name = package["name"]
        dest = src / ".lake/packages" / name
        if cache is not None:
            clone(src, cache / name, dest, PINS[name])
            git(dest, "remote", "set-url", "origin", package["url"])
            check(not list(dest.rglob(".lake")) and not list(dest.rglob("*.olean")),
                  f"unexpected prebuilt dependency {dest}")
        check(git(dest, "remote", "get-url", "origin") == package["url"]
              and git(dest, "rev-parse", "HEAD") == PINS[name]
              and not git(dest, "status", "--porcelain"), f"stale dependency {dest}")
    vendor = src / "third_party/ring-span-lite"
    check(len((vendor / "SHA256SUMS").read_text().splitlines()) == 2, "third-party pin inventory")
    command(vendor, "sha256sum", "--check", "--quiet", "SHA256SUMS")
    return {p: digest(src / p) for p in ("lean-toolchain", "lake-manifest.json", "fuzz/Cargo.lock",
                                        "third_party/ring-span-lite/SHA256SUMS")}


def sources(root):
    return root / "current", *(root / name for name, *_ in EXPORTS)


def initialize(root, cache, tree):
    revision = git(HERE, "rev-parse", "HEAD")
    folders = sources(root)
    src = folders[0]
    clone(root, HERE, src, revision)
    git(src, "remote", "remove", "origin")
    validate_readers(src)
    exports = {}
    for name, commit, pinned, receipt in EXPORTS:
        dest = root / name
        check(git(src, "rev-parse", commit + "^{tree}") == pinned, f"wrong {name} tree")
        git(src, "merge-base", "--is-ancestor", commit, revision)
        archive = root / (name + ".tar")
        git(src, "archive", "--format=tar", "-o", str(archive), commit)
        dest.mkdir()
        with tarfile.open(archive) as tar:
            tar.extractall(dest, filter="data")
        exports[name], exports[receipt] = commit, digest(archive)
    for folder in folders:
        check(not any((folder / p).exists() for p in (".lake", "fuzz/target"))
              and not list(folder.rglob("*.olean")), f"unexpected build products {folder}")
    pins = [packages(d, cache) for d in folders]
    check(all(p == pins[0] for p in pins), "different pinned inputs across arms")
    return dict(schema=3, checkout=str(root), revision=revision, pins=pins[0],
                **exports, machine=identity(src),
                sources=[tree.snapshot(d, sources=True) for d in folders],
                builds=[tree.snapshot(d) for d in folders], plan=plan.inventory(),
                pending=plan.PENDING, attempts=[], finished=False)


def validate_sources(root, state, tree, *, saved):
    folders = sources(root)
    src = folders[0]
    check(state["schema"] == 3 and state["checkout"] == str(root)
          and all(state[name] == commit for name, commit, *_ in EXPORTS)
          and state["pending"] == plan.PENDING, "wrong ledger")
    history.same(state["plan"], plan.inventory(), "stage inventory")
    for name, _, _, receipt in EXPORTS:
        archive = root / (name + ".tar")
        check(archive.is_file() and not archive.is_symlink() and digest(archive) == state[receipt],
              f"{name} archive changed")
    check(state["revision"] == git(src, "rev-parse", "HEAD") and
          not git(src, "status", "--porcelain", "--untracked-files=all"), "source checkout drift")
    validate_readers(src)
    check(all(packages(d) == state["pins"] for d in folders), "pin drift")
    check([tree.snapshot(d, sources=True) for d in folders] == state["sources"], "source drift")
    observed = [tree.snapshot(d) for d in folders]
    if saved:
        history.same(identity(src), state["machine"], "toolchain, environment or machine drift")
        check(observed == state["builds"], "build products changed since the last checkpoint")
    else:
        state["builds"] = observed


class Step:
    def __init__(self, work, record, done, replay):
        current, self.launch, self.v1, self.v2 = sources(work)
        stage = record.get("stage")
        self.src = (self.v1 if stage in history.STAGES else self.v2 if stage in plan.V2_STAGES
                    else self.launch if stage == "launch-build" else current)
        self.out = work / record["path"]
        self.record = record
        self.done = done
        self.replay = replay
        self.index = 0
        if not replay:
            self.out.mkdir()
            (self.out / "tmp").mkdir()
        check(not self.out.is_symlink() and self.out.is_dir(), f"missing stage {self.out}")

    def mkdir(self, *parts):
        p = self.out.joinpath(*parts)
        if not self.replay:
            p.mkdir(parents=True)
        check(p.is_dir() and not p.is_symlink(), f"missing folder {p}")
        return p

    def save(self, name, text):
        p = self.out / name
        if not self.replay:
            with p.open("x") as f:
                f.write(text)
        check(p.read_text() == text, f"stale derived report {p}")

    def call(self, *cmd, cwd=None, **options):
        i = self.index
        self.index += 1
        cwd = cwd or self.src
        args = list(map(str, cmd))
        log = self.out / f"{i:03}.log"
        settings = dict(TMPDIR=str(self.out / "tmp"),
                        EPHYRA_REGRESSIONS_DIR=str(self.out / f"regressions-{i}"))
        built = self.src.name + "-build"
        if built in self.done:
            settings["THESEUS"] = str(self.done[built] / "theseus")
        settings.update({k: str(v) for k, v in options.items()})
        expected = dict(argv=args, cwd=str(cwd), settings=settings, log=log.name)
        if not self.replay:
            Path(settings["EPHYRA_REGRESSIONS_DIR"]).mkdir()
            entry = dict(expected, started=time())
            self.record["commands"].append(entry)
            write(self.out / "commands.json", self.record["commands"])
            print("+", " ".join(args), flush=True)
            start = monotonic()
            with log.open("xb") as f:
                # Keep commands serial, including kernel replay and memory-heavy witnesses.
                proc = subprocess.Popen(args, cwd=cwd, env=dict(environment(), **settings),
                                        stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                except BaseException:
                    os.killpg(proc.pid, signal.SIGTERM)
                    proc.wait()
                    raise
            entry.update(code=proc.returncode, wall_s=monotonic()-start, peak_kib=usage.ru_maxrss)
            write(self.out / "commands.json", self.record["commands"])
        actual = self.record["commands"][i]
        check(all(actual.get(k) == v for k, v in expected.items())
              and type(actual["code"]) is int and actual["code"] == 0
              and actual["wall_s"] >= 0 and actual["peak_kib"] >= 0, f"failed or changed command {log}")
        return log

    def execute(self, name):
        result = plan.execute(name, self)
        check(self.index == len(self.record["commands"]) > 0
              and history.E.same_json(read(self.out / "commands.json"), self.record["commands"]),
              f"inconsistent command history {name}")
        return result


def retain_failure(work, record, tree, message):
    # A killed driver may leave a command with no recorded exit status.
    # Preserve the evidence available when the interruption is observed.
    folder = work / record["path"]
    folder.mkdir(exist_ok=True)
    check(not folder.is_symlink(), f"indirect failed stage {folder}")
    commands = folder / "commands.json"
    if not commands.exists():
        write(commands, [])
    record.update(status="failed", error=message, commands=read(commands), seal=tree.snapshot(folder))


def prefix(state, work, tree):
    done = {}
    for i, record in enumerate(state["attempts"]):
        check(len(done) < len(plan.STAGES), "extra attempted stage")
        name = plan.STAGES[len(done)]
        check(record["stage"] == name and record["path"] == f"{i:03}-{name}", "skipped stage")
        if record["status"] == "running":
            check(i + 1 == len(state["attempts"]), "unfinished attempt before retry")
            continue
        folder = work / record["path"]
        check(history.E.same_json(tree.snapshot(folder), record.get("seal")), f"changed evidence for {name}")
        if record["status"] == "failed":
            check(isinstance(record.get("error"), str) and
                  history.E.same_json(read(folder / "commands.json"), record["commands"]), "changed failed attempt")
            continue
        check(record["status"] == "ok", f"invalid status for {name}")
        history.same(Step(work, record, done, True).execute(name), record["result"], f"stale result {name}")
        done[name] = folder
    check(state["finished"] is (len(done) == len(plan.STAGES)), "inconsistent completion")
    return done


def run(work, state, tree, through, verify):
    ledger = work / "ledger.json"
    validate_sources(work, state, tree, saved=True)
    done = prefix(state, work, tree)
    print(f"Revalidated {len(done)} previous stages, none counted as new runs.", flush=True)
    if not verify:
        limit = len(plan.STAGES) if through is None else plan.STAGES.index(through)+1
        if state["attempts"] and state["attempts"][-1]["status"] == "running":
            retain_failure(work, state["attempts"][-1], tree, "interrupted before checkpoint")
            write(ledger, state)
        for name in plan.STAGES[len(done):limit]:
            record = dict(stage=name, path=f"{len(state['attempts']):03}-{name}",
                          status="running", commands=[])
            state["attempts"].append(record)
            write(ledger, state)
            print(f"Starting {name}", flush=True)
            try:
                step = Step(work, record, done, False)
                result = step.execute(name)
                validate_sources(work, state, tree, saved=False)
                record.update(status="ok", result=result, seal=tree.snapshot(step.out))
                done[name] = step.out
                state["finished"] = len(done) == len(plan.STAGES)
            except BaseException as exc:
                retain_failure(work, record, tree, str(exc))
                raise
            finally:
                write(ledger, state)
        # No later command may change earlier successful evidence.
        check(prefix(state, work, Tree()) == done, "prior stage changed")
    check(through is None or through in done, f"requested stage {through} has no successful evidence")
    print(f"Validated {len(done)}/{len(plan.STAGES)} implemented stages.")
    print("Pending gates:", ", ".join(state["pending"]) or "none")
    return 0 if through is not None or (state["finished"] and not state["pending"]) else 2


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("plan", "run", "resume", "check"))
    ap.add_argument("out", nargs="?", type=Path)
    ap.add_argument("--through", choices=plan.STAGES, help="stop after this stage, with partial credit only")
    ap.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                    help="source checkout parent for fresh pinned dependency clones")
    args = ap.parse_args()
    if args.action == "plan":
        print(json.dumps(plan.inventory(), indent=2))
        return
    if not args.out:
        ap.error("OUT required")
    work = args.out.resolve()
    check(not work.is_relative_to(HERE), "place output outside the source repository")
    if args.action == "run":
        work.mkdir()
    with (work / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        tree = Tree()
        ledger = work / "ledger.json"
        if args.action == "run":
            state = initialize(work, args.packages.resolve(), tree)
            write(ledger, state)
        else:
            state = read(ledger)
        sys.exit(run(work, state, tree, args.through, args.action == "check"))


if __name__ == "__main__":
    main()
