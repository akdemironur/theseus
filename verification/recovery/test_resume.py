"""Small Linux processes and temporary synthetic receipts. No build or acceptance data."""
from copy import deepcopy
from pathlib import Path
import signal
import sys
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import resume
import dispatch
import predecessor as p
import schedule
from checkpoints import Journal

sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from framework_accept import Tree, plan

pool = dispatch.pool
LABEL = "replay-20261218"


def memory():
    # The retry reserves 12 GiB. Only admission sees this synthetic capacity.
    return dict(available_kib=16*2**20, mem_available_kib=16*2**20, cpu_slots=1, cgroups={},
                oom=0, psi_some=0, psi_full=0, swap_in=0, swap_out=0, swap_total_kib=0, swap_free_kib=0)


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.lease = self.enterContext(p.lock(self.root / "lock", create=True))
        self.enterContext(patch.object(pool, "memory", memory))
        self.first, self.small, self.last = [f"{LABEL}.{i:03d}-list" for i in range(3)]
        self.tasks = [self.task(self.first, 128), self.task(self.small, 1), self.task(self.last, 1)]

    def task(self, name, mib, delay=0):
        cmd = ("import sys, time\nfrom pathlib import Path\n"
               f"time.sleep({delay})\nPath(sys.argv[1]).write_text(sys.argv[2])")

        def check(path):
            p.same(path.read_text(), name, "incorrect worker output")
            return name

        return dispatch.Task(name, dict(name=name), self.root,
                             lambda out: (sys.executable, "-I", "-B", "-c", cmd, str(out), name),
                             check, 10, mib)

    def journal(self, *, writing=True):
        return Journal(self.root, dict(test=True), Tree(), writing=writing)

    def submit(self, journal=None):
        self.j = journal or self.journal()
        self.before = self.j.seq
        result = dispatch.dispatch(self.j, LABEL, self.tasks, dict(LEAN_NUM_THREADS="1"), 1, self.lease)
        self.j.check_complete()
        schedule.validate(self.j)
        return result

    def stop(self):
        with self.assertRaises(pool.PoolError) as raised:
            self.submit()
        schedule.validate(self.j)
        return raised.exception

    def test_resume_repeated_batch_and_readback(self):
        # The last case was pending, so its first RSS stop can have a nonzero attempt index.
        failed, result, certificates = set(), {}, []

        def run(j):
            try:
                result.update(self.submit(j))
            finally:
                certificates.append(j.certificate(self.first))

        end = resume.retry_group(self.journal, self.journal(), LABEL, len(self.tasks), run, failed)
        self.assertIs(end, self.j)
        self.assertEqual(failed, {self.small, self.last})
        self.assertEqual(certificates, [end.certificate(self.first)] * 3)
        self.assertFalse(end.finished[self.last, 0]["result"]["launched"])
        for index, name in enumerate((self.small, self.last)):
            self.assertEqual(end.finished[name, index]["result"]["metrics"]["status"], "rss")
        self.assertEqual(self.j.history["failed"], 2)
        self.assertEqual(self.j.history["interrupted"], 1)
        for task in self.tasks[1:]:
            trial, _ = result[task.name]
            r = p.read(trial.path / "request.json")
            self.assertEqual((r["mib"], r["seconds"]), (12288, task.seconds))
            self.assertEqual(r["argv"], list(task.command(trial.path / "result")))
        before = Tree().snapshot(self.root)
        with patch.object(pool, "run", side_effect=AssertionError):
            self.assertEqual(result, self.submit(self.journal(writing=False)))
        self.assertEqual(self.j.cache, dict(hits=3))
        self.assertEqual(before, Tree().snapshot(self.root))

    def test_recover_both_arms(self):
        # Only substitute miniature work for the expensive driver stages.
        # The pools, failures, locks, journal, cache and retry logic are real.
        stages = ["current-build", "replay-a", "replay-b", "aggregate", "fresh-replay-b", "fresh-aggregate"]
        env = dict(LEAN_NUM_THREADS="1", THESEUS=str(self.root / "theseus"))
        api = SimpleNamespace(Tree=Tree, environment=lambda: dict(LEAN_NUM_THREADS="1"),
                              plan=SimpleNamespace(STAGES=stages, REPLAY=["a", "b"], GROUPS=["b"]))
        options = SimpleNamespace(extension_workers=1, campaign_workers=1, workers=1)
        inherited = {"current-build": self.root}
        ordered = []

        def single(j, k):
            return resume.operations.single(j, k, {}, lambda *_: k)

        def engine(A, j, original, ctx):
            single(j, "resolver")
            return self.root, "searchpath"

        def cases(j, label, src, root, count, resolver, path, actual, workers, lease):
            self.assertEqual((src, root, count, resolver, path, actual, workers, lease),
                             (self.root, self.root, 1, p.key(j.valid["resolver"][1]),
                              "searchpath", env, 1, self.lease))
            ordered.append(label)
            task = self.task(label + ".001-list", 1)
            dispatch.dispatch(j, label, [task], actual, workers, lease)

        def execute(A, original, j, ctx, done, lease, workers, *_):
            self.assertEqual(done, inherited)
            src, path = engine(A, j, original, ctx)
            for k in stages[1:]:
                if k.endswith("aggregate"):
                    single(j, k)
                    ordered.append(k)
                else:
                    cases(j, k, src, self.root, 1, j.certificate("resolver"), path, env, workers, lease)
                done[k] = self.root
            j.check_complete()
            return schedule.validate(j)

        self.enterContext(patch.object(resume.jobs, "campaign", return_value=(self.root, 1)))
        self.enterContext(patch.object(resume.operations, "engine", engine))
        self.enterContext(patch.object(resume.operations, "cases", cases))
        self.enterContext(patch.object(resume.runner, "execute", execute))
        j, report = resume.recover(api, self.root, self.root, dict(test=True), inherited, self.lease, options)
        self.assertEqual(ordered, ["replay-a", "replay-a", "replay-b", "replay-b",
                                   "replay-a", "replay-b", "aggregate", "fresh-replay-b", "fresh-replay-b",
                                   *stages[1:]])
        self.assertEqual(j.history["failed"], 3)
        self.assertEqual(j.history["ok"], 6)
        self.assertEqual(j.cache, dict(hits=5, misses=1))
        self.assertEqual(inherited, {"current-build": self.root})
        with patch.object(pool, "run", side_effect=AssertionError):
            reader = self.journal(writing=False)
            self.assertEqual(execute(api, self.root, reader, {}, dict(inherited), self.lease, 1), report)
            self.assertEqual(reader.cache, dict(hits=6))

    def test_retry_scope(self):
        for stem, groups in (("", plan.REPLAY), ("fresh-", plan.GROUPS)):
            labels = [stem + "replay-" + group for group in groups]
            for i, label in enumerate(labels):
                self.assertEqual(resume.arm(plan, label), labels[i:])
        for label in ("fresh-aggregate", "tables", "fresh-" + LABEL, "replay-unknown"):
            self.assertRaises(ValueError, resume.arm, plan, label)

    def test_retry_group_cap(self):
        with self.assertRaisesRegex(ValueError, "denominator"):
            resume.retry_group(self.journal, self.journal(), LABEL, 1, self.submit, set())
        self.assertEqual(self.j.history["pool"], 2)

    def test_wrong_exception_or_stale_pool(self):
        error = self.stop()
        for reason in ("worker exceeded budget", "worker failed"):
            matching = pool.PoolError(f"{reason}: {self.small}", error.summary)
            self.assertEqual(resume.retryable(self.j, LABEL, matching, self.before), {self.small})
        for message in ("insufficient memory", f"worker failed: {self.first}", str(error) + " extra"):
            self.assertRaises(ValueError, resume.retryable, self.j, LABEL,
                              pool.PoolError(message, error.summary), self.before)
        wrong = pool.PoolError(str(error), dict(error.summary, workers=2))
        self.assertRaises(ValueError, resume.retryable, self.j, LABEL, wrong, self.before)
        self.assertRaises(ValueError, resume.retryable, self.j, LABEL, error, self.j.seq)
        self.assertRaises(ValueError, resume.retryable, self.j, "replay-8731209", error, self.before)
        for field, value in (("poisoned", True), ("open", {"pending": None})):
            with patch.object(self.j, field, value):
                self.assertRaises(ValueError, resume.retryable, self.j, LABEL, error, self.before)

    def test_mixed_failure_and_pressure_controls(self):
        error = self.stop()
        reasons = {"inspection": "non-memory", "signal": "interrupted pool",
                   "launched": "unfinished running", "timeout": "non-memory",
                   "low peak": "invalid RSS", "bad total": "wall sum"}
        for change, reason in reasons.items():
            with self.subTest(change=change):
                j = deepcopy(self.j)
                stats = j.scheduling[-1]["stats"]
                if change == "inspection":
                    # Worker exit zero with a rejected artifact is still a hard failure.
                    row = j.finished[self.first, 0]
                    row["kind"] = "failed"
                    del row["result"]["coverage"]
                    row["result"]["error"] = "artifact mismatch"
                    j.history.update(ok=-1, failed=1)
                elif change == "signal":
                    stats["signum"] = int(signal.SIGINT)
                elif change == "launched":
                    j.finished[self.last, 0]["result"]["launched"] = True
                elif change == "bad total":
                    stats["sum_wall_s"] += 1
                else:
                    metrics = j.finished[self.small, 0]["result"]["metrics"]
                    if change == "timeout":
                        metrics["status"] = "timeout"
                    else:
                        metrics["peak_kib"] = 1024
                    stats["results"][self.small] = metrics.copy()
                    stats["peak_kib"] = max(m["peak_kib"] for m in stats["results"].values())
                if change != "bad total":
                    schedule.validate(j)
                # Exercise semantic checks even with a consistent synthetic final pool event.
                original_read = p.read
                path = j.events / f"{j.seq-1:08d}.json"
                event = dict(p.read(path), data=j.scheduling[-1])
                j.head = p.key(event)
                with patch.object(p, "read", lambda f: event if f == path else original_read(f)):
                    self.assertRaisesRegex(ValueError, reason, resume.retryable, j, LABEL,
                                           pool.PoolError(str(error), stats), self.before)

    def test_no_second_retry_after_raised_reservation(self):
        self.tasks = [self.task(self.small, 1, delay=1)]
        self.stop()
        with patch.object(pool, "_resident", lambda groups: {g: 13*2**20 for g in groups}):
            error = self.stop()
        self.assertEqual(self.j.finished[self.small, 1]["result"]["metrics"]["status"], "rss")
        self.assertRaises(ValueError, resume.retryable, self.j, LABEL, error, self.before)


if __name__ == "__main__":
    unittest.main()
