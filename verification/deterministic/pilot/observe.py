"""Bound actual kernel process lifetimes inside a replay worker (Linux)."""
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / "continuation"))
from checkpoints import publish
import framework_replay_parts as parts
from predecessor import canonical, digest, read, require, same


class Observation:
    """A local view for the two module lookups in the frozen invoke().

    Use the real tools on PATH (no elan wrapper). Never infer overlap from
    Popen-to-wait latency. Require a live wait4 poll *inside* each interval.
    Do not change command, environment, redirections, polling or budgets.
    """
    def __init__(self):
        self.completed = []
        self.active = None

    # invoke uses subprocess.STDOUT and os.{WNOHANG,waitstatus_to_exitcode}.
    STDOUT = subprocess.STDOUT
    pathsep = os.pathsep
    WNOHANG = os.WNOHANG
    waitstatus_to_exitcode = staticmethod(os.waitstatus_to_exitcode)
    sysconf = staticmethod(os.sysconf)

    def Popen(self, cmd, **kwargs):
        require(self.active is None, "nested child")
        argv = list(map(str, cmd))
        row = dict(worker=os.getpid(), cmd=argv, start_ns=monotonic_ns(),
                   log=str(kwargs["stdout"].name), path=kwargs["env"]["LEAN_PATH"],
                   threads=kwargs["env"]["LEAN_NUM_THREADS"])
        child = subprocess.Popen(cmd, **kwargs)
        try:
            exe = Path(f"/proc/{child.pid}/exe").resolve(strict=True)
            require(exe == Path(os.environ["PATH"].split(os.pathsep)[0]) / argv[0], "tool wrapper")
            require(os.getpgid(child.pid) == os.getpgrp(), "escaped process group")
            row.update(pid=child.pid, group=os.getpgrp(), exe=str(exe), exec_ns=monotonic_ns(),
                       alive_ns=None, polls=0)
            self.active = row
            return child
        except BaseException:
            child.kill()
            child.wait()
            raise

    def wait4(self, pid, flags):
        row = self.active
        require(pid == row["pid"] and flags == os.WNOHANG, "unexpected wait")
        before = monotonic_ns()
        got, status, usage = os.wait4(pid, flags)
        if got:
            row.update(end_ns=monotonic_ns(), exit=os.waitstatus_to_exitcode(status),
                       cpu_s=usage.ru_utime + usage.ru_stime, peak_kib=usage.ru_maxrss)
            self.completed.append(row)
            self.active = None
        else:
            # WNOHANG returned zero. This particular child was still alive
            # at 'before', even if this worker was descheduled during wait4.
            row.update(alive_ns=before, polls=row["polls"] + 1)
        return got, status, usage


COMBINED = ["Theseus.Applications." + m for m in
            ("Credit", "Owner", "Remit", "RemitLink", "RemitWitness", "RemitExact")]


def combined(src, folder, lean_path, *, writing=False, runner=None):
    """Unique and Bonus in payment.cpp. No change to the generated case schema."""
    r = runner or parts.frozen(src)
    plan = [("inventory", ["lean", "--run", str(r.INSPECTOR), *COMBINED]),
            ("kernel", ["leanchecker", "-v", *COMBINED])]
    if writing:
        rows = []
        args = r.argparse.Namespace(seconds=240, rss_mib=0)
        for tag, cmd in plan:
            r.invoke(folder / (tag+".log"), cmd, dict(os.environ, LEAN_PATH=lean_path), args, rows)
        publish(folder / "commands.json", rows)
    stages = read(folder / "commands.json")
    for (tag, cmd), entry in zip(plan, stages, strict=True):
        log = folder / (tag+".log")
        same(entry, dict(command=cmd, log=log.name, log_sha256=digest(log), status=0,
                         wall_s=entry["wall_s"], peak_kib=entry["peak_kib"]), "combined command")
        require(entry["peak_kib"] > 0 and entry["wall_s"] > 0, "missing costs")
    lines = (folder / "inventory.log").read_text().splitlines()
    graph = {}
    for name, line in zip(COMBINED, lines, strict=True):
        mod, resolved, count, deps = line.split("\t")
        obj = src / ".lake/build/lib/lean" / Path(*name.split(".")).with_suffix(".olean")
        same([mod, str((src / resolved).resolve())], [name, str(obj)], "combined resolution")
        graph[name] = dict(constants=int(count), imports=sorted(set(deps.split())),
                           olean=digest(obj), source=digest(src / Path(*name.split(".")).with_suffix(".lean")))
    r.replay_outputs((folder / "kernel.log").read_text().splitlines(), COMBINED)
    external = sorted({m for v in graph.values() for m in v["imports"]} - set(COMBINED))
    return dict(graph=graph, external=external, modules=COMBINED, stages=stages,
                family="combined", directory="payment", status="pass")


def run(root, name, out, lean_path):
    r = parts.frozen(Path.cwd())
    monitor = Observation()
    r.subprocess = r.os = monitor
    # Use only the frozen case runner. Its own file, import and kernel
    # checks are repeated independently by the coordinator in a clean reader.
    start = monotonic_ns()
    root = canonical(root)
    out = parts.destination(r, root, out)
    out.mkdir()
    if name == "payment":
        combined(Path.cwd(), out, lean_path, writing=True, runner=r)
        publish(out.parent / "children.json", monitor.completed)
        return
    report = parts.base(r, lean_path)
    args = r.argparse.Namespace(run=root, out=out, case=name, seconds=240, rss_mib=0)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path)
    require("LEAN_SRC_PATH" not in env and name, "invalid case environment")
    try:
        r.cases(args, env, report)
        require(not report["failures"], "case failed")
    finally:
        report["wall_s"] = (monotonic_ns()-start)/1e9
        r.write(out / "summary.json", report)
        publish(out.parent / "children.json", monitor.completed)


def checked(folder, row, path, prefix, worker):
    """Check each PID, log, path, command and interval against independent evidence."""
    out = folder / "result"
    inventory = (out / row["stages"][0]["log"]).read_text().splitlines()
    scratch = Path(inventory[0].split("\t")[1]).parent
    expected_path = path if row["family"] == "combined" else str(scratch) + os.pathsep + path
    children = read(folder / "children.json")
    same(len(children), 2, "child count")
    prior = worker["started_ns"]
    stop = prior + round(worker["metrics"]["wall_s"] * 1e9)
    for entry, stage in zip(children, row["stages"], strict=True):
        name = stage["command"][0]
        pid = worker["metrics"]["pid"]
        same(entry, dict(worker=pid, group=pid, cmd=stage["command"],
                         exe=str(prefix / "bin" / name), log=str(out / stage["log"]),
                         path=expected_path, threads="1", exit=0,
                         peak_kib=stage["peak_kib"], **{k:entry[k] for k in
                         ("pid", "polls", "start_ns", "exec_ns", "alive_ns", "end_ns", "cpu_s")}),
             "child identity")
        require(all(type(entry[k]) is int and entry[k] > 0 for k in
                    ("pid", "polls", "start_ns", "exec_ns", "alive_ns", "end_ns")),
                "missing process observation")
        require(entry["pid"] != pid and prior <= entry["start_ns"] < entry["exec_ns"]
                < entry["alive_ns"] < entry["end_ns"] <= stop, "invalid process window")
        require(0 < entry["end_ns"] - entry["start_ns"] <= stage["wall_s"]*1e9
                and 0 < entry["cpu_s"] <= worker["metrics"]["cpu_s"] + .00001,
                "invalid child costs")
        prior = entry["end_ns"]
    first, kernel = children
    require(first["pid"] != kernel["pid"] and kernel["cmd"][0:2] == ["leanchecker", "-v"],
            "wrong kernel process")
    return dict(job=worker["metrics"]["key"], batch=worker["batch"],
                identity=digest(folder / "request.json"), output=str(folder), **kernel)


def overlap(kernels):
    """A strict lower bound excluding wrapper, launch and exit collection time."""
    for i, a in enumerate(kernels):
        for b in kernels[i+1:]:
            if a["batch"] != b["batch"]:
                continue
            left, right = max(a["exec_ns"], b["exec_ns"]), min(a["alive_ns"], b["alive_ns"])
            if left < right:
                require(all(a[k] != b[k] for k in ("job", "worker", "pid", "output", "identity"))
                        and a["pid"] != b["worker"] and b["pid"] != a["worker"], "shared job")
                return dict(first=a, second=b, overlap_ns=right-left)


if __name__ == "__main__":
    run(*sys.argv[1:])
