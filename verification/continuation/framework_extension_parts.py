"""One isolated extension stage. A is the protected frozen framework_accept module."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
from time import monotonic, time
import tomllib

SPARSE = "index.crates.io-1949cf8c6b5b557f"
SOURCE = "registry+https://github.com/rust-lang/crates.io-index"


def checked(ok, why):
    if not ok:
        raise ValueError(why)


def directory(path):
    p = Path(path).absolute()
    checked(p.resolve() == p and p.is_dir(), f"missing or indirect directory {p}")
    return p


def regular(path):
    checked(path.resolve() == path and path.is_file(), f"missing or indirect file {path}")
    return path


def isolated(root):
    """cp -a can preserve internal links. Reject any link out of the private tree."""
    counts, links = Counter(), {}
    for path in root.rglob("*"):
        st = path.lstat()
        if stat.S_ISLNK(st.st_mode):
            checked(path.resolve().is_relative_to(root), f"external link {path}")
        elif stat.S_ISREG(st.st_mode):
            if st.st_nlink > 1:
                key = st.st_dev, st.st_ino
                counts[key] += 1
                links[key] = st.st_nlink
        else:
            checked(stat.S_ISDIR(st.st_mode), f"unexpected file type {path}")
    checked(counts == links, "external hard link in worker tree")


def registry(A, src, cargo, origin=None):
    """Copy only the official sparse index records and available, locked crate archives."""
    home = Path(origin) if origin else cargo
    locked = tomllib.loads(regular(src / "fuzz/Cargo.lock").read_text())["package"]
    inventory = {}

    def include(path, expected=None):
        f = regular(home / "registry" / path)
        digest = A.digest(f)
        checked(expected is None or digest == expected, f"wrong Cargo checksum {path}")
        inventory[str(path)] = digest
        if origin:
            target = cargo / "registry" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(f, target)
            checked(A.digest(target) == digest, "changed while copying Cargo input")
        return f

    index = Path("index") / SPARSE
    config = A.read(include(index / "config.json"))
    checked(config == {"dl": "https://static.crates.io/crates", "api": "https://crates.io"},
            "unsupported registry configuration")
    for pkg in locked:
        if "source" not in pkg:
            checked(pkg["name"] == "theseus-differential", "unknown workspace package")
            continue
        checked(pkg["source"] == SOURCE and re.fullmatch(r"[a-zA-Z0-9_-]+", pkg["name"])
                and re.fullmatch(r"[a-zA-Z0-9_.+-]+", pkg["version"]), "unexpected Cargo source")
        name = pkg["name"].lower()
        prefix = (str(len(name)) if len(name) < 3 else "3/" + name[0] if len(name) == 3
                  else name[:2] + "/" + name[2:4])
        include(index / ".cache" / prefix / name)
        archive = Path("cache") / SPARSE / f"{pkg['name']}-{pkg['version']}.crate"
        # Target-only crates (e.g. Windows) need not be in the Linux cache.
        # No fallback to fetching any missing archive is permitted.
        if (home / "registry" / archive).exists():
            include(archive, pkg["checksum"])
        else:
            inventory[str(archive)] = None
    return inventory


def inputs(A, original, tree):
    state = A.read(regular(original / "ledger.json"))
    checked(state["schema"] == 3 and state["checkout"] == str(original), "wrong historical archive")
    A.history.same(A.plan.inventory(), state["plan"], "wrong extension protocol")
    A.history.same(A.environment(), state["machine"]["env"], "different base environment")
    done = {}
    for i, rec in enumerate(state["attempts"]):
        name = rec["stage"]
        if rec["status"] == "ok" and name in ("ordinary", "current-build"):
            checked(name not in done and rec["path"] == f"{i:03}-{name}", "invalid stage origin")
            done[name] = directory(original / rec["path"])
            A.history.same(tree.snapshot(done[name]), rec["seal"], "changed extension prerequisite")
    checked(set(done) == {"ordinary", "current-build"}, "missing extension prerequisites")
    return state, done


def stable(A, tree, src):
    """Exclude only Cargo target products and Git internals from the equivalence check."""
    lake = directory(src / ".lake")
    pkg = directory(lake / "packages")
    checked({p.name for p in pkg.iterdir()} == set(A.PINS), "changed package inventory")
    roots = [p for p in lake.iterdir() if p != pkg] + list(pkg.iterdir())
    return dict(source=tree.snapshot(src, sources=True),
                lean={str(p.relative_to(src)): tree.snapshot(directory(p)) if p.is_dir()
                      else A.digest(regular(p)) for p in roots})


def tools(A, src, env, state):
    # Called on the isolated clone during production only. No git or tool invocation on read.
    checked(A.git(src, "--no-optional-locks", "rev-parse", "HEAD") == state["revision"]
            and A.git(src, "--no-optional-locks", "rev-parse", "--show-toplevel") == str(src)
            and not A.git(src, "--no-optional-locks", "status", "--porcelain", "--untracked-files=all"),
            "wrong copied checkout")
    A.history.same(A.packages(src), state["pins"], "different dependency pins")
    for pkg in A.PINS:
        path = src / ".lake/packages" / pkg
        checked(A.git(path, "--no-optional-locks", "rev-parse", "--show-toplevel") == str(path),
                "nonlocal dependency")
    for tool, version in state["machine"]["versions"].items():
        result = subprocess.check_output([tool, "--version"], cwd=src, env=env, text=True, timeout=180)
        checked(result.strip() == version, f"changed {tool} after relocation")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=src, env=env, text=True, timeout=60)
    return str(Path(prefix.strip()).resolve() / "lib/lean")


def check_path(src, system, log):
    base = regular(log).read_text().strip()
    resolved = [(src / path).resolve() for path in base.split(os.pathsep)]
    checked(base and "\n" not in base and src / ".lake/build/lib/lean" in resolved
            and all(p.is_relative_to(src / ".lake") or p == Path(system) for p in resolved),
            "nonlocal project import path")


def runner(A, cargo, system):
    class ExtensionStep(A.Step):
        def call(self, *cmd, cwd=None, **options):
            # The original Step validates the precise argv, cwd, environment
            # settings and exit code for both the live and replay paths.
            checked(cwd is None and not {"CARGO_HOME", "GIT_OPTIONAL_LOCKS"}.intersection(options),
                    "unexpected extension override")
            options["CARGO_HOME"] = str(cargo)
            options["GIT_OPTIONAL_LOCKS"] = "0"
            if not self.replay:
                self.launch_extension_command(cmd, options)
            replay, self.replay = self.replay, True
            try:
                log = super().call(*cmd, **options)
                if cmd == ("lake", "env", "printenv", "LEAN_PATH"):
                    check_path(self.src, system, log)
                return log
            finally:
                self.replay = replay

        def launch_extension_command(self, cmd, options):
            i = self.index
            settings = dict(TMPDIR=str(self.out / "tmp"),
                            EPHYRA_REGRESSIONS_DIR=str(self.out / f"regressions-{i}"),
                            THESEUS=str(self.done["current-build"] / "theseus"))
            settings.update({k: str(v) for k, v in options.items()})
            Path(settings["EPHYRA_REGRESSIONS_DIR"]).mkdir()
            log = self.out / f"{i:03}.log"
            args = list(map(str, cmd))
            entry = dict(argv=args, cwd=str(self.src), settings=settings, log=log.name, started=time())
            self.record["commands"].append(entry)
            A.write(self.out / "commands.json", self.record["commands"])
            print("+", " ".join(args), flush=True)
            start = monotonic()
            with log.open("xb") as stream:
                proc = subprocess.Popen(args, cwd=self.src, env=dict(A.environment(), **settings),
                                        stdout=stream, stderr=subprocess.STDOUT)
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                except BaseException:
                    proc.kill()
                    proc.wait()
                    raise
            entry.update(code=proc.returncode, wall_s=monotonic()-start, peak_kib=usage.ru_maxrss)
            A.write(self.out / "commands.json", self.record["commands"])
    return ExtensionStep


def invoke(A, work, done, stage, cargo, replay, selected, system, action=None):
    record = dict(stage=stage, path="job", commands=A.read(regular(work / "job/commands.json")) if replay else [])
    step = runner(A, cargo, system)(work, record, done, replay)
    if action is not None:
        checked(selected is None, "unexpected selector")
        step.P = A.plan
        result = action(step)
        checked(step.index == len(record["commands"]) > 0, "wrong generated command history")
        A.history.same(A.read(regular(step.out / "commands.json")), record["commands"], "generated commands")
        return result
    if selected is None:
        result = step.execute(stage)
    else:
        # Same development selector as scripts/framework_development.py.
        base = step.call("lake", "env", "printenv", "LEAN_PATH").read_text().strip()
        checked(base and "\n" not in base, "invalid development import path")
        result = A.plan.extension_batch(step, selected, base)
        checked(step.index == len(record["commands"]), "extra development commands")
    checked(sum(c["argv"] == ["lake", "env", "printenv", "LEAN_PATH"]
                for c in record["commands"]) == 1, "missing extension import path")
    return result


def perform(A, original, work, stage, replay, selected=None, *, action=None, tree=None):
    original, work = directory(original), directory(work)
    checked(not work.is_relative_to(original) and not original.is_relative_to(work), "nonisolated extension")
    tree = tree or A.Tree()
    state, done = inputs(A, original, tree)
    source, src, cargo = directory(original / "current"), work / "current", work / "cargo"
    receipt = work / "extension.json"
    env = dict(A.environment(), CARGO_HOME=str(cargo), GIT_OPTIONAL_LOCKS="0")
    checked(env["CARGO_NET_OFFLINE"] == "true", "offline Cargo required")
    identity = dict(stage=stage, source=str(source), revision=state["revision"], env=env,
                    original_ledger=A.digest(original / "ledger.json"), build=state["builds"][0],
                    tool_versions=state["machine"]["versions"])
    if not replay:
        checked(not any(work.iterdir()), "new empty extension attempt required")
        home = Path(A.environment().get("CARGO_HOME", Path(env["HOME"]) / ".cargo")).resolve()
        for place in (home, *(p / ".cargo" for p in (src, *src.parents))):
            checked(not any((place / file).exists() for file in ("config", "config.toml")),
                    "unsupported local Cargo configuration")
        subprocess.run(["cp", "-a", "--reflink=auto", "--", source, src],
                       env=A.environment(), cwd=work, check=True)
        isolated(src)
        A.history.same(tree.snapshot(src), identity["build"], "copy differs from pinned build")
        A.history.same(tree.snapshot(src, sources=True), state["sources"][0], "copy differs from sources")
        copied = registry(A, src, cargo, home)
        A.history.same(copied, registry(A, src, cargo), "changed staged registry")
        system = tools(A, src, env, state)
    else:
        saved = A.read(regular(receipt))
        A.history.same(identity, saved["identity"], "extension input drift")
        copied = saved["registry"]
        system = saved["system"]
    expected = stable(A, tree, source)
    A.history.same(expected["source"], state["sources"][0], "changed historical input")
    A.history.same(tree.snapshot(source), identity["build"], "changed historical build")
    A.history.same(stable(A, tree, directory(src)), expected, "different extension inputs")
    checked(A.digest(regular(src / ".lake/build/bin/theseus")) ==
            A.digest(regular(done["current-build"] / "theseus")), "wrong extension CLI")
    result = invoke(A, work, done, stage, cargo, replay, selected, system, action)
    if not replay:
        checked(tools(A, src, env, state) == system, "changed toolchain root")
        A.history.same(stable(A, tree, src), expected, "changed sources, dependencies or Lean outputs")
        readback = invoke(A, work, done, stage, cargo, True, selected, system, action)
        A.history.same(readback, result, "failed extension replay")
    isolated(src)
    isolated(directory(cargo))
    A.history.same(registry(A, src, cargo), copied, "changed locked Cargo inputs")
    evidence = dict(identity=identity, registry=copied, stable=expected, result=result, system=system,
                    final_build=tree.snapshot(src), job=tree.snapshot(directory(work / "job")),
                    cargo=tree.snapshot(cargo))
    if replay:
        A.history.same(evidence, saved, "changed extension evidence")
    else:
        A.write(receipt, evidence)
    return result


def execute(A, original, work, group, replay=False):
    checked(group in A.plan.EXTENSIONS, "unknown extension group")
    return perform(A, original, work, "extension-" + group, replay)


def development(A, original, work, selector="sources.1", replay=False):
    # Every seed is replaced before the selection can reach a command.
    entries = {}
    for group, rows in A.plan.EXTENSIONS.items():
        for i, entry in enumerate(rows):
            entries[f"{group}.{i}"] = dict(entry, seed=84026001 + len(entries))
    receipt = [(k, v["script"], v["replay"], v["seed"], v["variants"]) for k, v in entries.items()]
    checked(A.plan.hash_text(json.dumps(receipt)) ==
            "8dc008ad9893cf72a235c1027aae5a1236805b2b8c8adf02da532de4885f3d6c", "wrong development selectors")
    return perform(A, original, work, "development-" + selector, replay, entries[selector])
