"""Linux-only admission control for independent, isolated command workers.

The caller owns a single-writer checkpoint and supplies a closed dependency
graph of pending jobs. Already certified predecessors must first be checked
by the caller. Worker commands must wait for their entire process group and
never change groups, daemonize, or write shared products. Use absolute search
paths to immutable dependencies plus the job's own outputs. Keep callbacks
short: process accounting and admission run on the same parent thread.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass, replace
import fcntl
import graphlib
import math
import os
from pathlib import Path
import signal
import subprocess
import time


@dataclass(frozen=True)
class Job:
    key: str
    argv: tuple[str, ...]
    cwd: Path
    env: dict[str, str]
    log: Path
    timeout_s: float
    rss_mib: int
    deps: tuple[str, ...] = ()


class PoolError(RuntimeError):
    def __init__(self, message, summary):
        super().__init__(message)
        self.summary = summary


class PoolInterrupted(KeyboardInterrupt):
    def __init__(self, signum, summary):
        super().__init__(f"worker pool interrupted by signal {signum}")
        self.signum = signum
        self.summary = summary


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _positive(x):
    return type(x) in (float, int) and math.isfinite(x) and x > 0


def _validate(jobs, workers, reserve_mib, poll_s):
    _require(type(workers) is int and 1 <= workers <= 6, "workers must be 1..6")
    _require(type(reserve_mib) is int and reserve_mib > 0, "invalid memory reserve")
    _require(_positive(poll_s) and 0.01 <= poll_s <= 1, "invalid poll interval")
    index, paths, logs = {}, {}, {}
    for j in jobs:
        _require(isinstance(j.key, str) and j.key and j.key not in index, "missing or duplicate job")
        _require(j.argv and not isinstance(j.argv, str) and all(isinstance(a, str) for a in j.argv),
                 f"invalid command {j.key}")
        _require(len(set(j.deps)) == len(j.deps) and not isinstance(j.deps, str), "invalid dependencies")
        _require(_positive(j.timeout_s) and type(j.rss_mib) is int and j.rss_mib > 0,
                 f"invalid limits {j.key}")
        _require(j.cwd.is_dir() and j.cwd.resolve() == j.cwd, f"invalid working directory {j.key}")
        _require(j.log.parent.is_dir() and j.log.resolve() == j.log and not j.log.exists()
                 and j.log not in logs, f"log must be new and exclusive {j.log}")
        logs[j.log] = j.key
        _require(j.env.get("LEAN_NUM_THREADS") == "1", f"expected one Lean thread {j.key}")
        for var in ("TMPDIR", "EPHYRA_REGRESSIONS_DIR"):
            d = Path(j.env.get(var, ""))
            _require(d.is_dir() and d.resolve() == d and d not in paths, f"invalid or shared {var} {j.key}")
            paths[d] = j.key
        # Freeze the supplied commands before a callback can alter the job list.
        index[j.key] = Job(j.key, tuple(j.argv), j.cwd, dict(j.env), j.log,
                           j.timeout_s, j.rss_mib, tuple(j.deps))
    _require(index, "empty worker graph")
    for p, name in {**paths, **logs}.items():
        _require(all(paths.get(parent, name) == name for parent in p.parents),
                 f"overlapping private paths {name}")
    for name, j in index.items():
        _require(set(j.deps) <= index.keys(), f"missing dependency {name}")
    graphlib.TopologicalSorter({key: j.deps for key, j in index.items()}).prepare()
    return index


def _psi(file):
    values = {}
    for line in file.read_text().splitlines():
        name, *entries = line.split()
        v = float(dict(x.split("=") for x in entries)["avg10"])
        _require(0 <= v <= 100, "invalid pressure")
        values[name] = v
    return values["some"], values["full"]


def _limit(token):
    if token == "max":
        return None
    value = int(token)
    _require(value >= 0, "invalid cgroup limit")
    return value


def _control_dirs():
    # Deliberately restrict this backend to Linux with the unified hierarchy.
    entry, = Path("/proc/self/cgroup").read_text().splitlines()
    root = Path("/sys/fs/cgroup")
    _require(entry.startswith("0::/") and (root / "cgroup.controllers").is_file(),
             "need a readable cgroup v2 hierarchy")
    path = root / entry[4:]
    _require(path.resolve() == path and path.is_relative_to(root), "invalid cgroup path")
    while path != root:
        _require((path / "memory.max").is_file(), f"missing memory accounting {path}")
        yield path
        path = path.parent
    if (root / "memory.max").is_file():
        yield root


def memory():
    """Measure available physical memory. Never count free swap as RAM."""
    info = {k: int(v.split()[0]) for k, v in
            (line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())}
    vm = dict(line.split() for line in Path("/proc/vmstat").read_text().splitlines())
    available = info["MemAvailable"]
    _require(0 <= available <= info["MemTotal"] and 0 <= info["SwapFree"] <= info["SwapTotal"],
             "invalid memory readings")
    some, full = _psi(Path("/proc/pressure/memory"))
    cpus = len(os.sched_getaffinity(0))
    controls = {}
    for path in _control_dirs():
        def read(name):
            return (path / name).read_text().strip()
        current = int(read("memory.current"))
        high, maximum = map(_limit, [read("memory.high"), read("memory.max")])
        _require(current >= 0, "invalid memory use")
        for limit in (high, maximum):
            if limit is not None:
                available = min(available, max(0, limit-current) // 1024)
        events = dict(row.split() for row in read("memory.events").splitlines())
        quota, period = read("cpu.max").split()
        if _limit(quota) is not None:
            cpus = min(cpus, max(1, int(quota) // int(period)))
        ps, pf = _psi(path / "memory.pressure")
        some, full = max(some, ps), max(full, pf)
        controls[str(path)] = dict(current=current, high=high, maximum=maximum,
                                   swap=int(read("memory.swap.current")),
                                   swap_max=_limit(read("memory.swap.max")),
                                   events={k: int(events[k]) for k in ("high", "max", "oom", "oom_kill")})
    _require(cpus > 0, "empty CPU affinity")
    return dict(available_kib=available, mem_available_kib=info["MemAvailable"], cpu_slots=cpus,
                swap_total_kib=info["SwapTotal"], swap_free_kib=info["SwapFree"],
                swap_in=int(vm["pswpin"]), swap_out=int(vm["pswpout"]), oom=int(vm["oom_kill"]),
                psi_some=some, psi_full=full, cgroups=controls)


def _pressure(before, now, reserve):
    """Back off on pressure for this interval. Existing swap occupancy alone is not churn."""
    _require(before["cgroups"].keys() == now["cgroups"].keys(), "process cgroup moved")
    high = False
    oom = now["oom"] > before["oom"]
    for path, info in now["cgroups"].items():
        prior = before["cgroups"][path]["events"]
        events = info["events"]
        oom |= any(events[k] > prior[k] for k in ("oom", "oom_kill"))
        high |= any(events[k] > prior[k] for k in ("max", "high"))
    if oom or now["available_kib"] < reserve // 4:
        raise RuntimeError("critical memory pressure or OOM")
    if now["available_kib"] < reserve:
        return "reserve"
    if high:
        return "cgroup"
    if now["psi_some"] >= 1.0 or now["psi_full"] >= 0.1:
        return "pressure"
    # Counters are cumulative between backoffs. One MiB of page movement
    # (or any with little swap left) is enough to drain to a single worker.
    delta = sum(now[k] - before[k] for k in ("swap_in", "swap_out"))
    if delta > 0 and (delta * os.sysconf("SC_PAGE_SIZE") >= 2**20 or
                      now["swap_free_kib"] * 10 < now["swap_total_kib"]):
        return "swap"
    return None


def _resident(groups):
    """Conservative sampled process-group RSS. Shared pages can be counted twice."""
    pages = dict.fromkeys(groups, 0)
    with os.scandir("/proc") as entries:
        for entry in entries:
            if not entry.name.isdigit():
                continue
            try:
                group = os.getpgid(int(entry.name))
                if group in pages:
                    # Field 24. Process names can contain embedded ')' and spaces.
                    fields = Path(entry.path, "stat").read_text(errors="replace").rsplit(")", 1)[1].split()
                    if int(fields[2]) == group:
                        pages[group] += max(0, int(fields[21]))
            except (FileNotFoundError, ProcessLookupError):
                continue
    return {g: n * os.sysconf("SC_PAGE_SIZE") // 1024 for g, n in pages.items()}


def _signal_group(pid, sig):
    try:
        os.killpg(pid, sig)
        return True
    except ProcessLookupError:
        return False


@dataclass
class _Active:
    job: Job
    proc: subprocess.Popen
    start: float
    samples: int = 0
    peak: int = 0

    def finish(self, reason=None):
        """Poll a leader, or cancel a live process group and reap adopted children."""
        pid = self.proc.pid
        got, code, usage = os.wait4(pid, os.WNOHANG)
        if got:
            # Even during cancellation, preserve workers that already completed.
            reason = None
        elif reason is None:
            return None
        else:
            _signal_group(pid, signal.SIGKILL)
            _, code, usage = os.wait4(pid, 0)
        self.proc.returncode = os.waitstatus_to_exitcode(code)
        cpu = usage.ru_utime + usage.ru_stime
        self.peak = max(self.peak, usage.ru_maxrss)
        stray = False
        # A failed worker may have left a verifier behind. The parent is a
        # subreaper, so even orphaned grandchildren are eventually collected.
        while True:
            try:
                got, _, child = os.wait4(-pid, os.WNOHANG)
                if not got:
                    # Only signal a group with a live child of this subreaper.
                    _signal_group(pid, signal.SIGKILL)
                    _, _, child = os.wait4(-pid, 0)
            except ChildProcessError:
                break
            cpu += child.ru_utime + child.ru_stime
            self.peak = max(self.peak, child.ru_maxrss)
            stray = True
        if reason is None:
            reason = ("failed" if self.proc.returncode or stray else
                      "rss" if self.peak > self.job.rss_mib * 1024 else "ok")
        return dict(key=self.job.key, pid=pid, status=reason, returncode=self.proc.returncode,
                    wall_s=time.monotonic()-self.start, cpu_s=cpu, peak_kib=self.peak,
                    samples=self.samples, stray=stray)


class _Pool:
    def __init__(self, plan, workers, reserve_mib, poll_s, on_start, on_finish, fds, drain):
        self.plan = plan
        self.waiting = dict(plan)
        self.workers = workers
        self.reserve = reserve_mib * 1024
        self.poll_s = poll_s
        self.on_start = on_start
        self.on_finish = on_finish
        self.fds = fds
        self.drain = drain
        self.running = {}
        self.results = {}
        self.started = time.monotonic()
        self.interrupt = None
        self.first = self.last = None
        self.peak = self.max_running = self.samples = 0
        self.minimum = self.throttle = None
        self.restricted = False
        self.baseline = self.quiet = None

    def backoff(self, now):
        """One slot while under pressure. Reopen only after five quiet seconds.

        Recheck the original RSS allowances and reserve on every admission,
        including after recovery. Count swap cumulatively since recovery,
        and restart the quiet period on any new pressure indication.
        """
        reason = _pressure(self.baseline or self.first, now, self.reserve)
        if reason:
            if not self.restricted:
                event = dict(reason=reason, sample=self.samples, observed=now, at_ns=time.monotonic_ns())
                if self.throttle is None:
                    self.throttle = event
                else:
                    self.throttle["transitions"].append(event)
            self.restricted = True
            self.baseline, self.quiet = now, None
        elif self.restricted:
            mark = dict(sample=self.samples, observed=now, at_ns=time.monotonic_ns())
            if self.quiet is None:
                self.quiet = mark
            elif mark["at_ns"] - self.quiet["at_ns"] >= 5_000_000_000:
                self.throttle.setdefault("transitions", []).append(dict(quiet=self.quiet, resumed=mark))
                self.baseline, self.quiet = now, None
                self.restricted = False

    def signal(self, signum, _frame):
        # Only set a flag. In particular never interrupt Popen before tracking
        # the PID, a wait4 before recording its result, or a checkpoint write.
        self.interrupt = signum

    def finish(self, active, reason=None):
        result = active.finish(reason)
        if result is not None:
            key = active.job.key
            del self.running[key]
            self.results[key] = result
            self.peak = max(self.peak, result["peak_kib"])
            self.on_finish(active.job, result.copy())

    def start(self, job):
        with job.log.open("xb") as output:
            if self.on_start is not None:
                self.on_start(replace(job, env=dict(job.env)))
            if self.interrupt:
                return
            start = time.monotonic()
            proc = subprocess.Popen(job.argv, cwd=job.cwd, env=job.env, pass_fds=self.fds,
                                    stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT,
                                    start_new_session=True)
        self.running[job.key] = _Active(job, proc, start)
        self.max_running = max(self.max_running, len(self.running))
        del self.waiting[job.key]

    def tick(self):
        for active in list(self.running.values()):
            self.finish(active)
        if self.interrupt:
            return
        bad = [key for key, row in self.results.items() if row["status"] != "ok"]
        if bad and (not self.drain or not self.running):
            raise RuntimeError(f"worker failed: {bad[0]}")
        if not self.running and not self.waiting:
            return
        values = _resident(a.proc.pid for a in self.running.values()) if self.running else {}
        self.peak = max(self.peak, sum(values.values()))
        reserved = 0
        # Keep a complete sample even if checking the first worker aborts
        # the group. The aggregate peak includes all these processes.
        for active in self.running.values():
            active.peak = max(active.peak, values[active.proc.pid])
            active.samples += 1
        for active in list(self.running.values()):
            rss = values[active.proc.pid]
            limit = active.job.rss_mib * 1024
            if rss > limit or time.monotonic()-active.start > active.job.timeout_s:
                self.finish(active, "rss" if rss > limit else "timeout")
                if self.results[active.job.key]["status"] != "ok":
                    if not self.drain or not self.running:
                        raise RuntimeError(f"worker exceeded budget: {active.job.key}")
                    bad.append(active.job.key)
                continue
            # Reserve each still-running job's unused allowance, even if it
            # has not started its heavy child process yet.
            reserved += max(0, limit-rss)
        self.last = now = memory()
        self.samples += 1
        if self.first is None:
            self.first = now
            self.minimum = now["available_kib"]
        self.minimum = min(self.minimum, now["available_kib"])
        self.backoff(now)
        if bad:
            if not self.running:
                raise RuntimeError(f"worker failed: {bad[0]}")
            # Preserve independently running jobs, but never start more
            # work after an error. Critical pressure and signals still abort.
            return
        slots = 1 if self.restricted else min(self.workers, now["cpu_slots"])
        remaining = now["available_kib"] - self.reserve - reserved
        for j in list(self.waiting.values()):
            if len(self.running) >= slots or self.interrupt:
                break
            if remaining >= j.rss_mib * 1024 and all(k in self.results for k in j.deps):
                self.start(j)
                remaining -= j.rss_mib * 1024
        if self.waiting and not self.running and not self.interrupt:
            raise RuntimeError("insufficient memory for any ready job")

    def summary(self):
        elapsed = time.monotonic() - self.started
        cpu = sum(r["cpu_s"] for r in self.results.values())
        busy = sum(r["wall_s"] for r in self.results.values())
        return dict(workers=self.workers, max_running=self.max_running,
                    reserve_mib=self.reserve // 1024, poll_s=self.poll_s, samples=self.samples,
                    elapsed_s=elapsed, cpu_s=cpu, sum_wall_s=busy, peak_kib=self.peak,
                    worker_utilization=busy/(elapsed*self.workers), avg_cpus=cpu/elapsed,
                    min_available_kib=self.minimum, first=self.first, last=self.last,
                    throttle=self.throttle, signum=self.interrupt,
                    pending=list(self.waiting), running=list(self.running),
                    results={k: self.results[k] for k in self.plan if k in self.results})

    def execute(self):
        error = None
        try:
            while (self.running or self.waiting) and not self.interrupt:
                self.tick()
                if self.running and not self.interrupt:
                    time.sleep(self.poll_s)
        except BaseException as exc:
            error = exc
        finally:
            # A callback failure cannot suppress cancellation of its siblings.
            for active in list(self.running.values()):
                try:
                    self.finish(active, "interrupted")
                except BaseException as exc:
                    error = error or exc
        report = self.summary()
        if self.interrupt:
            raise PoolInterrupted(self.interrupt, report) from error
        if error is not None:
            raise PoolError(str(error), report) from error
        return report


def run(jobs, *, workers, on_finish, on_start=None, reserve_mib=2048, poll_s=0.15, lock_fd=None, drain=False):
    """Run a dependency-closed batch on the dedicated main thread.

    With drain, stop admission after a worker error and keep monitoring
    all other active jobs until their own exits or limits.

    on_start(job) runs before launch. on_finish(job, result) runs once per
    launched process including failures and cancellations. Exceptions from
    callbacks also abort dispatch. Terminal results are ordered by the input
    plan in the returned report or in the exception's .summary attribute.

    Pass the continuation's exclusive flock via lock_fd. Workers inherit the
    open file description so a killed parent cannot admit a concurrent writer.
    Close the FD on exit, never explicitly unlock it in the worker. These
    process groups must not fork detached tasks. Private TMPDIR, regressions
    and log paths belong to this attempt only. Inner tool time and heartbeat
    limits must remain in force, independently of these outer watchdogs.
    """
    plan = _validate(jobs, workers, reserve_mib, poll_s)
    _require(callable(on_finish) and (on_start is None or callable(on_start)), "invalid callbacks")
    _require(signal.getsignal(signal.SIGCHLD) == signal.SIG_DFL, "need waitable child processes")
    fds = ()
    if lock_fd is not None:
        _require(type(lock_fd) is int and lock_fd > 2, "invalid lock fd")
        fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fds = (lock_fd,)
    pool = _Pool(plan, workers, reserve_mib, poll_s, on_start, on_finish, fds, drain)
    # PR_GET_CHILD_SUBREAPER / PR_SET_CHILD_SUBREAPER, local to this parent.
    prctl = ctypes.CDLL(None, use_errno=True).prctl
    old = ctypes.c_int()
    _require(prctl(37, ctypes.byref(old), 0, 0, 0) == 0, "cannot read child subreaper state")
    _require(prctl(36, 1, 0, 0, 0) == 0, "cannot adopt worker descendants")
    handlers = {}
    try:
        for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            handlers[sig] = signal.signal(sig, pool.signal)
        return pool.execute()
    finally:
        for sig, handler in handlers.items():
            signal.signal(sig, handler)
        _require(prctl(36, old.value, 0, 0, 0) == 0, "cannot restore child subreaper state")
