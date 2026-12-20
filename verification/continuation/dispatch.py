"""Run a dependency-ready group. One writer verifies and publishes each result."""
from dataclasses import dataclass
from pathlib import Path
import time
from uuid import uuid4

from checkpoints import publish
import framework_pool as pool
from predecessor import key, read, require, same


@dataclass(frozen=True)
class Task:
    name: str
    inputs: dict
    cwd: Path
    command: object  # function of private output directory
    verify: object   # function of private output directory, returns JSON-compatible coverage
    seconds: int
    mib: int

    def job(self, trial, environment):
        path = trial.path
        env = dict(environment, TMPDIR=str(path / "tmp"),
                   EPHYRA_REGRESSIONS_DIR=str(path / "regressions"))
        return pool.Job(self.name, tuple(self.command(path / "result")), self.cwd,
                        env, path / "worker.log", self.seconds, self.mib)


def recipe(job):
    return dict(argv=list(job.argv), cwd=str(job.cwd), env=job.env, stdout=str(job.log),
                stderr="stdout", seconds=job.timeout_s, mib=job.rss_mib)


def inspect(task, trial, job, record):
    """Recompute success independently of the stored class or the process log."""
    same(read(trial.path / "request.json"), recipe(job), f"job recipe {task.name}")
    m = record["metrics"]
    require(set(m) == {"key", "pid", "returncode", "status", "wall_s", "cpu_s", "samples",
                       "peak_kib", "stray"} and m["key"] == task.name and m["status"] == "ok"
            and m["stray"] is False and type(m["returncode"]) is int and m["returncode"] == 0
            and type(m["pid"]) is int and m["pid"] > 0 and 0 < m["peak_kib"] <= 1024*task.mib
            and m["wall_s"] > 0 and m["cpu_s"] >= 0 and m["samples"] >= 0,
            f"invalid worker outcome {task.name}")
    require(record["started_ns"] > 0 and 1 <= record["workers"] <= 6
            and len(record["batch"]) == 32 and job.log.is_file() and not job.log.is_symlink(),
            f"missing worker receipt {task.name}")
    return task.verify(trial.path / "result")


def active_seconds(records):
    """Union of successful worker intervals, within each uninterrupted batch."""
    batches = {}
    for record in records:
        start = record["started_ns"]
        duration = round(record["metrics"]["wall_s"] * 1e9)
        batches.setdefault(record["batch"], []).append((start, start + duration))
    total = 0
    for rows in batches.values():
        end = 0
        for left, right in sorted(rows):
            total += max(0, right - max(end, left))
            end = max(end, right)
    return total / 1e9


def dispatch(journal, label, tasks, env, workers, lease, *, reserve_mib=3072):
    """Validate existing receipts before starting any pending verifier."""
    names = [t.name for t in tasks]
    require(names and len(set(names)) == len(names), "missing or duplicate tasks")
    work = {}
    results = {}
    queued = []
    launched = {}
    batch = uuid4().hex

    def start(job):
        launched[job.key] = time.monotonic_ns()

    def finish(job, metrics):
        task, trial = work[job.key]
        record = dict(batch=batch, workers=workers, started_ns=launched[job.key], metrics=metrics)
        status = metrics["status"]
        if status != "ok":
            journal.finish(trial, "interrupted" if status == "interrupted" else "failed", record)
            return
        try:
            record["coverage"] = inspect(task, trial, job, record)
        except BaseException as e:
            journal.finish(trial, "failed", dict(record, error=str(e)))
            raise
        journal.finish(trial, "ok", record)
        results[job.key] = trial, record

    for task in tasks:
        inputs = dict(label=label, task=task.name, selection=task.inputs, environment=env,
                      cwd=str(task.cwd), seconds=task.seconds, mib=task.mib)
        trial, saved = journal.lookup(task.name, inputs)
        job = task.job(trial, env)
        if saved is not None:
            same(inspect(task, trial, job, saved), saved["coverage"], f"coverage {task.name}")
            results[task.name] = trial, saved
            continue
        publish(trial.path / "request.json", recipe(job))
        for path in ("tmp", "regressions"):
            (trial.path / path).mkdir()
        work[task.name] = task, trial
        queued.append(job)
    if queued:
        try:
            stats = pool.run(queued, workers=workers, reserve_mib=reserve_mib, on_finish=finish,
                             on_start=start, lock_fd=lease, poll_s=0.08)
        except (pool.PoolError, pool.PoolInterrupted) as failure:
            stats = failure.summary
            raise
        finally:
            for name, (_, trial) in work.items():
                if not journal.poisoned and name in journal.open:
                    journal.finish(trial, "interrupted",
                                   dict(launched=name in launched, reason="no terminal worker receipt"))
            if not journal.poisoned and "stats" in locals():
                journal.append("pool", label=label, batch=batch,
                               jobs={name: trial.index for name, (_, trial) in work.items()}, stats=stats)
    require(set(results) == set(names), f"incomplete batch {label}")
    return {k: results[k] for k in names}


def summarize(results):
    return dict(successes=len(results), identity=key({k: record for k, (_, record) in results.items()}),
                busy_s=active_seconds([record for _, record in results.values()]))
