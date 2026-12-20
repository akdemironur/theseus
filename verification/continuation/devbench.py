"""Development-only extension equivalence panel, outside all acceptance evidence.

Use python3 -I -B devbench.py run READER ORIGINAL OUT [--third] [--workers 2]
and python3 -I -B devbench.py check READER ORIGINAL OUT. The original must be
independently checked and quiescent at the protected prefix. Never use a live
or unsealed checkout. Both arms get a separate full copy per selector.
"""
from argparse import ArgumentParser
from contextlib import contextmanager
from itertools import groupby
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
from time import monotonic, sleep

HERE = Path(__file__).resolve()
CONT = HERE.parent
sys.path.insert(0, str(CONT))
import framework_extension_parts as X
import framework_pool as pool
import predecessor as P
from predecessor import digest, read, require, same
from checkpoints import publish

PANEL = ("ownership.0", "owners.1", "sources.2")
DRIVERS = ("disposal", "automatic_owner --variant gated", "integral_casts")
LIMIT = 1800
MIB = 4096
RESERVE = 3072


def selection(A, n):
    import framework_development as D
    require(Path(D.__file__) == A.HERE / "scripts/framework_development.py" and D.A is A, "wrong selector reader")
    require(n in (2, 3), "wrong development denominator")
    entries = D.entries()  # all seeds overwritten and the assignment digest checked
    result = {k: entries[k] for k in PANEL[:n]}
    for script, entry in zip(DRIVERS, result.values()):
        require(entry["script"] == script.split() and entry["stream"] not in A.plan.STREAMS
                and 84026001 <= entry["seed"] <= 84026031, "unsupported development variant")
    return result


def preflight(A, original, n, workers):
    require(1 <= workers <= n, "invalid worker count")
    state, _ = X.inputs(A, original, A.Tree())
    require(state["revision"] == P.REVISION and all(a["status"] != "running" for a in state["attempts"]),
            "wrong or active prefix")
    mapping = P.mapping(A, original, state, pilot=True)
    entries = selection(A, n)
    src = original / "current"
    proofbin = X.regular(src / "fuzz/target/debug/examples/proofs")
    require(os.access(proofbin, os.X_OK), "sealed proofs example required")
    same(A.Tree().snapshot(src), state["builds"][0], "original current tree")
    return dict(revision=P.REVISION, prefix=mapping["predecessor"], reader=str(A.HERE),
                original=str(original), proofs=digest(proofbin), entries=entries,
                workers=workers, seconds=LIMIT, rss_mib=MIB, reserve_mib=RESERVE,
                files={p.name: digest(p) for p in (HERE, *(CONT / name for name in (
                    "predecessor.py", "framework_extension_parts.py", "checkpoints.py", "framework_pool.py")))})


def elapsed(start):
    return monotonic() - start


def cpu():
    return sum(s.ru_utime + s.ru_stime for s in
               (resource.getrusage(resource.RUSAGE_SELF), resource.getrusage(resource.RUSAGE_CHILDREN)))


@contextmanager
def interrupts():
    requested = []
    old = {}
    try:
        for sig in (signal.SIGINT, signal.SIGHUP, signal.SIGTERM):
            old[sig] = signal.signal(sig, lambda signum, _: requested.append(signum))
        yield requested
    finally:
        for sig, handler in old.items():
            signal.signal(sig, handler)


def timed_reference(A, src, log, args, env):
    # Original Step.call starts a separate session per command. Keep it
    # serial outside the pool. On interrupt SIGINT lets Step clean it up.
    require(pool.memory()["available_kib"] >= (MIB + RESERVE)*1024, "insufficient memory for reference")
    started = monotonic()
    samples = peak = 0
    with log.open("xb") as out, interrupts() as requested:
        child = subprocess.Popen(args, cwd=src, env=env, stdout=out, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            while True:
                pid, code, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(code)
                    break
                if requested:
                    raise KeyboardInterrupt
                require(elapsed(started) < LIMIT, "development selector deadline")
                # The immediate child of the Python driver heads Step's session.
                try:
                    children = Path(f"/proc/{child.pid}/task/{child.pid}/children").read_text().split()
                except (FileNotFoundError, ProcessLookupError):
                    children = []
                resident = sum(pool._resident([child.pid, *map(int, children)]).values())
                samples += 1
                peak = max(peak, resident)
                require(resident <= MIB*1024, "development selector memory")
                sleep(0.1)
        finally:
            if child.returncode is None:
                child.send_signal(signal.SIGINT)
                child.wait()
    measurements = dict(wall_s=elapsed(started), cpu_s=usage.ru_utime+usage.ru_stime,
                        pid=child.pid, samples=samples, peak_kib=max(peak,usage.ru_maxrss),
                        code=child.returncode)
    publish(log.with_suffix(".metrics.json"), measurements)
    require(not requested and child.returncode == 0 and usage.ru_maxrss <= MIB*1024, f"failed reference {log}")


def reference(A, original, work, selector, entry, writing):
    src, cargo = work / "current", work / "cargo"
    tree = A.Tree()
    state = read(original / "ledger.json")
    env = dict(A.environment(), CARGO_HOME=str(cargo), TMPDIR=str(work / "tmp"),
               EPHYRA_REGRESSIONS_DIR=str(work / "regressions"), GIT_OPTIONAL_LOCKS="0")
    argv = ["python3", "-B", "scripts/framework_development.py", "run", str(work / "batches"),
            "--only", selector]
    if writing:
        work.mkdir()
        (work / "tmp").mkdir()
        (work / "regressions").mkdir()
        home = Path(A.environment().get("CARGO_HOME", Path(env["HOME"]) / ".cargo")).resolve()
        for place in (home, *(p / ".cargo" for p in (src, *src.parents))):
            require(not any((place / file).exists() for file in ("config", "config.toml")),
                    "unsupported local Cargo configuration")
        subprocess.run(["cp", "-a", "--reflink=auto", "--", original / "current", src],
                       cwd=work, env=A.environment(), check=True)
        X.isolated(src)
        same(tree.snapshot(src), state["builds"][0], "reference clone")
        records = X.registry(A, src, cargo, home)
        same(records, X.registry(A, src, cargo), "reference registry")
        system = X.tools(A, src, env, state)
        timed_reference(A, src, work / "driver.log", argv, env)
        same(X.tools(A, src, env, state), system, "reference system")
        publish(work / "inputs.json", dict(registry=records, system=system, argv=argv, env=env))
    logged = read(work / "inputs.json")
    same(logged["env"], env, "reference environment")
    same(logged["argv"], argv, "reference command")
    same(logged["registry"], X.registry(A, src, cargo), "reference cargo")
    same(X.stable(A, tree, src), X.stable(A, tree, original / "current"), "reference dependencies")
    X.isolated(cargo)
    X.isolated(src)
    # Original batch(..., True) with the copied checkout's path, without
    # executing a reader from the evidence directory.
    parent = work / "batches"
    same([p.name for p in parent.iterdir()], [selector], "reference selector")
    folder = parent / selector
    commands = read(folder / "commands.json")
    step = A.Step(parent, dict(path=selector, commands=commands),
                  {"current-build": src / ".lake/build/bin"}, True)
    step.src = src
    path = step.call("lake", "env", "printenv", "LEAN_PATH")
    X.check_path(src, logged["system"], path)
    result = A.plan.extension_batch(step, entry, path.read_text().strip())
    require(step.index == len(commands), "extra reference command")
    metrics = read(work / "driver.metrics.json")
    require(metrics["code"] == 0 and 0 < metrics["peak_kib"] <= MIB*1024
            and 0 < metrics["wall_s"] <= LIMIT and metrics["cpu_s"] >= 0, "reference resources")
    return result


def normalized(value, substitutions):
    if isinstance(value, str):
        for prefix, variable in substitutions:
            value = value.replace(str(prefix), variable)
        if value and all(line.startswith("replaying ") for line in value.splitlines()):
            return sorted(value.splitlines())
        return value
    if isinstance(value, list):
        return [normalized(v, substitutions) for v in value]
    if isinstance(value, dict):
        data = {}
        for k, v in value.items():
            if k in ("started", "wall_s", "peak_kib", "olean_bytes"):
                require(type(v) in (int, float) and v >= 0, "invalid numeric metadata")
                continue
            if k == "times":
                require(all(type(t) in (int, float) and t >= 0 for t in v.values()), "invalid module timings")
                v = sorted(v)
            data[k] = normalized(v, substitutions)
        return data
    return value


def driver_log(text, argv, substitutions):
    """Compare Cargo progress separately from the ordered verifier output."""
    value = normalized(text, substitutions)
    if argv[:3] != ["python3", "-B", "fuzz/automatic_owner.py"] or not isinstance(value, str):
        return value
    lines = value.splitlines(keepends=True)
    for i, line in enumerate(lines):
        if re.fullmatch(r"    Finished `dev` profile \[unoptimized \+ debuginfo\] target\(s\) in [0-9]+\.[0-9]+s\n",
                        line):
            lines[i] = line.rsplit(" in ", 1)[0] + " in $TIME\n"

    def compile_progress(line):
        return re.fullmatch(r"   Compiling [A-Za-z0-9_-]+ v[0-9]+\.[0-9]+\.[0-9]+(?: \(\$SRC/fuzz\))?\n",
                            line) is not None

    result = []
    for progress, group in groupby(lines, compile_progress):
        result.extend(sorted(group) if progress else group)
    return "".join(result)


def inventory(src, job, candidate):
    commands = read(job / "commands.json")
    dirs = [p for p in (job / "tmp").iterdir() if p.is_dir() and (p / "summary.json").is_file()]
    require(len(dirs) == 1, "missing extension archive")
    archive = X.directory(dirs[0])
    cli = X.regular(Path(commands[0]["settings"]["THESEUS"]))
    same(digest(cli), digest(archive / "theseus"), "selector CLI")
    subs = [(cli, "$CLI"), (src, "$SRC"), (archive, "$CAMPAIGN"), (job, "$JOB")]
    for cmd in commands:
        if candidate:
            same(cmd["settings"].pop("CARGO_HOME"), str(src.parent / "cargo"), "private Cargo path")
            same(cmd["settings"].pop("GIT_OPTIONAL_LOCKS"), "0", "private Git settings")
    files, objects = {}, {}
    for entry in commands:
        name = entry["log"]
        files["driver/" + name] = P.key(driver_log(X.regular(job / name).read_text(), entry["argv"], subs))
    for file in sorted(archive.rglob("*")):
        rel = str(file.relative_to(archive))
        if file.is_symlink():
            require(file.resolve().is_relative_to(src), "external campaign symlink")
            files[rel] = normalized(os.readlink(file), subs)
        elif file.is_dir():
            continue
        elif file.suffix == ".json":
            files[rel] = P.key(normalized(read(file), subs))
        elif file.suffix == ".log":
            files[rel] = P.key(normalized(file.read_text(), subs))
        elif file.suffix == ".olean":
            objects[rel] = digest(file)
        else:
            # Exact bytes, including every C++ and Lean input and both translations.
            files[rel] = digest(file)
    return dict(commands=normalized(commands, subs), files=files, objects=sorted(objects)), objects


def candidate_job(A, original, out, selector, writing):
    root = out / selector
    if writing:
        root.mkdir()
        (root / "tmp").mkdir()
        (root / "regressions").mkdir()
    command = ("python3", "-I", "-B", str(HERE), "worker", str(A.HERE), str(original), str(root), selector)
    env = dict(A.environment(), TMPDIR=str(root / "tmp"), EPHYRA_REGRESSIONS_DIR=str(root / "regressions"))
    recipe = dict(argv=command, env=env, cwd=str(root), seconds=LIMIT, rss_mib=MIB)
    if writing:
        publish(root / "request.json", recipe)
    same(recipe, read(root / "request.json"), "worker recipe")
    return pool.Job(selector, command, root, env, root / "worker.log", LIMIT, MIB)


def candidate(A, original, root, selector):
    require(selector in PANEL, "development jobs only")
    require(root == Path.cwd() and root.name == selector, "wrong worker directory")
    result = root / "result"
    result.mkdir()
    X.development(A, original, result, selector)


def verify(A, original, out, context):
    entries = context["entries"]
    ref, revised = out / "reference", out / "adapter"
    stats = read(out / "pool.json")
    for root in (ref, revised):
        same(sorted(p.name for p in root.iterdir()), sorted(entries), "branch denominator")
    same(sorted(stats["results"]), sorted(entries), "selector coverage")
    require(not stats["pending"] and not stats["running"] and stats["workers"] == context["workers"]
            and stats["elapsed_s"] > 0 and 0 < stats["max_running"] <= context["workers"]
            and stats["reserve_mib"] == RESERVE and not stats["signum"],
            "incomplete pool")
    cases = {}
    for selector, entry in entries.items():
        baseline = ref / selector
        trial = revised / selector
        work = trial / "result"
        old = reference(A, original, baseline, selector, entry, False)
        new = X.development(A, original, work, selector, replay=True)
        same(old, new, "outcome " + selector)
        same(read(baseline / "inputs.json")["registry"], read(work / "extension.json")["registry"],
             "registry " + selector)
        result = stats["results"][selector]
        require(result["status"] == "ok" and result["returncode"] == 0 and not result["stray"]
                and 0 < result["peak_kib"] <= MIB*1024, "failed worker")
        before, obs1 = inventory(baseline / "current", baseline / "batches" / selector, False)
        after, obs2 = inventory(work / "current", work / "job", True)
        same(before["commands"], after["commands"], "commands " + selector)
        diff = [p for p in sorted(set(before["files"]) | set(after["files"]))
                if before["files"].get(p) != after["files"].get(p)]
        require(not diff, f"changed {selector} files: {diff}")
        same(before, after, "evidence " + selector)
        expected = candidate_job(A, original, revised, selector, False)
        cases[selector] = dict(result=new, normalized=before, different_object_bytes=[
            path for path in obs1 if obs1[path] != obs2[path]], candidate_argv=expected.argv,
            reference_metrics=read(baseline / "driver.metrics.json"), worker_metrics=result,
            raw_reference=A.Tree().snapshot(baseline), raw_candidate=A.Tree().snapshot(trial))
    stats_ref = read(out / "reference.json")
    return dict(protocol="development-only", inputs=context, selectors=cases, pool=stats,
                reference=stats_ref, throughput_ratio=stats_ref["elapsed_s"]/stats["elapsed_s"])


def benchmark(A, original, out, n, workers, writing, lease):
    context = preflight(A, original, n, workers)
    if writing:
        out.mkdir()
        publish(out / "context.json", context)
        ref = out / "reference"
        ref.mkdir()
        started, start_cpu = monotonic(), cpu()
        for key, entry in context["entries"].items():
            reference(A, original, ref / key, key, entry, True)
        publish(out / "reference.json", dict(elapsed_s=elapsed(started), cpu_s=cpu()-start_cpu))
        revised = out / "adapter"
        revised.mkdir()
        jobs = [candidate_job(A, original, revised, key, True) for key in context["entries"]]
        try:
            stats = pool.run(jobs, workers=workers, reserve_mib=RESERVE, lock_fd=lease,
                             poll_s=0.1, on_finish=lambda *_: None)
        except (pool.PoolError, pool.PoolInterrupted) as failure:
            publish(out / "pool.json", failure.summary)
            raise
        publish(out / "pool.json", stats)
    same(read(out / "context.json"), context, "development identity")
    same(context, preflight(A, original, n, workers), "unchanged predecessor")
    result = verify(A, original, out, context)
    if writing:
        publish(out / "equivalence.json", result)
    same(result, read(out / "equivalence.json"), "development result")
    print(json.dumps(dict(arms={k: c["result"] for k, c in result["selectors"].items()},
                          serial_s=result["reference"]["elapsed_s"], workers=result["pool"]["workers"],
                          observed_concurrency=result["pool"]["max_running"],
                          scheduled_s=result["pool"]["elapsed_s"], ratio=result["throughput_ratio"]),
                     sort_keys=True))


def controls():
    from tempfile import TemporaryDirectory
    def reject(call):
        try:
            call()
        except ValueError:
            return
        raise AssertionError("accepted changed evidence")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        def sample(tag, candidate):
            work = root / tag
            src = work / "current"
            cli = src / ".lake/build/bin/theseus"
            cli.parent.mkdir(parents=True)
            cli.write_bytes(b"pin")
            job = work / "job"
            folder = job / "tmp" / ("archive-" + tag)
            folder.mkdir(parents=True)
            (folder / "summary.json").write_text('{"passed":2}')
            (folder / "case.cpp").write_text("test")
            (folder / "Code.lean").write_text("test")
            (folder / "Code.olean").write_bytes(tag.encode())
            (folder / "theseus").write_bytes(b"pin")
            settings = dict(THESEUS=str(cli))
            if candidate:
                settings.update(CARGO_HOME=str(work / "cargo"), GIT_OPTIONAL_LOCKS="0")
            (job / "commands.json").write_text(json.dumps([dict(log="000.log", argv=["sample"],
                settings=settings, cwd=str(src), wall_s=len(tag), code=0)]))
            (job / "000.log").write_text(str(folder))
            return src, job
        a = sample("reference", False)
        b = sample("new", True)
        old, raw = inventory(*a, False)
        new, other = inventory(*b, True)
        same(old, new, "normalized controls")
        require(raw != other, "byte variation control")
        folder = next((b[1] / "tmp").iterdir())
        for file in ("case.cpp", "Code.lean", "summary.json", "Code.olean"):
            item = folder / file
            original = item.read_bytes()
            if file.endswith(".olean"):
                item.unlink()
            elif file.endswith(".json"):
                item.write_text('{"passed":1}')
            else:
                item.write_bytes(b"changed")
            reject(lambda: same(old, inventory(*b, True)[0], "mutation"))
            item.write_bytes(original)
        for key, value, changed in (("native", [1], [2]), ("goal", "a", "b"),
                                    ("status", 0, 1), ("times", {"A": 1}, {"B": 2})):
            reject(lambda: same(normalized({key: value}, []), normalized({key: changed}, []), "field"))
    owner = ["python3", "-B", "fuzz/automatic_owner.py"]
    a, b = "   Compiling first v0.2.0\n", "   Compiling second v1.0.0\n"
    done = "    Finished `dev` profile [unoptimized + debuginfo] target(s) in 15.59s\n"
    log = a+b+done+"one pass\ntwo pass\n"
    shuffled = b+a+done.replace("15.59", "15.71")+"one pass\ntwo pass\n"
    same(driver_log(log, owner, []), driver_log(shuffled, owner, []), "progress order")
    for changed in (a+log, log.replace(a, ""), log.replace("0.2", "0.3"), log+"error\n",
                    log.replace("one pass\ntwo pass", "two pass\none pass"), log.replace("15.59", "nan")):
        reject(lambda: same(driver_log(log, owner, []), driver_log(changed, owner, []), "changed log"))
    reject(lambda: same(driver_log(log, [], []), driver_log(shuffled, [], []), "other driver"))
    print("synthetic selector equivalence controls passed")


def main():
    cli = ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest="cmd", required=True)
    modes.add_parser("test")
    for action in ("run", "check", "worker"):
        sub = modes.add_parser(action)
        sub.add_argument("reader", type=Path)
        sub.add_argument("original", type=Path)
        sub.add_argument("out", type=Path)
        if action == "worker":
            sub.add_argument("selector", choices=PANEL)
        elif action == "run":
            sub.add_argument("--third", action="store_true")
            sub.add_argument("--workers", type=int, default=2)
    args = cli.parse_args()
    if args.cmd == "test":
        return controls()
    A = P.load(args.reader)
    original, out = P.canonical(args.original), P.canonical(args.out)
    require(not out.is_relative_to(original) and not original.is_relative_to(out), "benchmark is not isolated")
    if args.cmd == "worker":
        return candidate(A, original, out, args.selector)
    with P.lock(original / "lock") as lease:
        if args.cmd == "run":
            P.supervise()
        if args.cmd == "run":
            n, workers = 2 + int(args.third), args.workers
        else:
            logged = read(out / "context.json")
            n, workers = len(logged["entries"]), logged["workers"]
        benchmark(A, original, out, n, workers, args.cmd == "run", lease)


if __name__ == "__main__":
    main()
