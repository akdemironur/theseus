"""No builds. End-to-end writer controls with real small processes and interrupted leases."""
from pathlib import Path
from dataclasses import replace
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoints import Journal
from dispatch import Task, active_seconds, dispatch
import framework_pool as pool
import schedule
import predecessor as p


def memory():
    return dict(available_kib=2**20, mem_available_kib=2**20, cpu_slots=6, cgroups={}, oom=0, psi_some=0, psi_full=0,
                swap_in=0, swap_out=0, swap_total_kib=0, swap_free_kib=0)


class Dispatch(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name).resolve()
        lease = p.lock(self.path / "lock", create=True)
        self.fd = lease.__enter__()
        self.addCleanup(lease.__exit__, None, None, None)

    def task(self, name, line=""):
        cmd = ("import os,signal,sys,time\nfrom pathlib import Path\n" + line +
               "\nPath(sys.argv[1]).write_text(" + repr(name) + ")")

        def inspect(path):
            p.require(path.read_text() == name, "wrong result")
            return name
        return Task(name, dict(name=name, action=line), self.path,
                    lambda path: (sys.executable, "-B", "-c", cmd, str(path)), inspect, 8, 64)

    def submit(self, tasks, workers=1, writing=True, repair=False, readings=memory):
        j = Journal(self.path, dict(revision=1), A.Tree(), writing=writing, repair=repair)
        self.journal = j
        with patch.object(pool, "memory", readings):
            results = dispatch(j, "batch", tasks, dict(LEAN_NUM_THREADS="1"), workers, self.fd,
                               reserve_mib=32)
        j.check_complete()
        schedule.validate(j)
        return results

    def test_resume(self):
        tasks = [self.task("slow", "time.sleep(.12)"), self.task("fast")]
        out = self.submit(tasks, workers=2)
        self.assertEqual(list(out), ["slow", "fast"])
        self.assertEqual(len(self.journal.scheduling), 1)
        before = A.Tree().snapshot(self.path)
        with patch.object(pool, "run", side_effect=AssertionError):
            self.assertEqual(out, self.submit(tasks, writing=False))
            self.assertEqual(self.journal.cache, dict(hits=2))
        self.assertEqual(before, A.Tree().snapshot(self.path))
        (out["fast"][0].path / "result").write_text("corrupt")
        with self.assertRaisesRegex(ValueError, "stale artifact"):
            self.submit(tasks, writing=False)
        fixed = self.submit(tasks, repair=True)
        self.assertEqual(self.journal.cache, dict(hits=1, artifact=1, misses=1))
        self.assertEqual(fixed["slow"], out["slow"])
        self.assertNotEqual(fixed["fast"], out["fast"])
        self.assertEqual(fixed, self.submit(tasks, writing=False))

    def test_interrupt_and_retry(self):
        first = self.task("first")
        stop = self.task("stop", "os.kill(os.getppid(),signal.SIGINT); time.sleep(3)")
        last = self.task("last")
        with self.assertRaises(pool.PoolInterrupted):
            self.submit([first, stop, last])
        self.assertEqual(self.journal.history["interrupted"], 2)
        self.submit([first, self.task("stop"), last])
        self.assertEqual(self.journal.cache, dict(hits=1, misses=2))

    def test_retry_after_outer_rss_stop(self):
        first = self.task("completed")
        short = replace(self.task("heavy"), mib=1)
        tasks = [first, short]
        with self.assertRaises(pool.PoolError):
            self.submit(tasks)
        self.assertEqual(self.journal.finished["heavy", 0]["result"]["metrics"]["status"], "rss")
        done = self.journal.certificate(first.name)
        # The machine can now admit a larger reservation. No proof argument changes.
        def large():
            return dict(memory(), available_kib=16*2**20, mem_available_kib=16*2**20)

        out = self.submit(tasks, readings=large)
        self.assertEqual(self.journal.certificate(first.name), done)
        self.assertEqual(self.journal.cache, dict(hits=1, misses=1))
        self.assertEqual(self.journal.history["failed"], 1)
        for task, limit in [(first, first.mib), (short, 12288)]:
            trial = out[task.name][0]
            request = p.read(trial.path / "request.json")
            self.assertEqual(request["argv"], list(task.command(trial.path / "result")))
            self.assertEqual((request["mib"], request["seconds"]), (limit, task.seconds))
        self.assertEqual(out, self.submit(tasks, writing=False))

    def test_status_and_duplicate(self):
        task = self.task("error", "sys.exit(1)")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.submit([task, task])
        with self.assertRaises(pool.PoolError):
            self.submit([task])
        schedule.validate(self.journal)
        self.assertFalse(self.journal.valid)
        self.assertEqual(self.journal.history["failed"], 1)

    def test_nonadditive_wall(self):
        rows = [dict(batch=b, started_ns=s*10**9, metrics={"wall_s": duration})
                for b, s, duration in [("a", 1, 4), ("a", 3, 5), ("a", 10, 2), ("b", 1, 2)]]
        self.assertEqual(active_seconds(rows), 11)

    def test_verifier_failure_is_not_an_exit_failure(self):
        def reject(_path):
            raise ValueError("unacceptable output")
        task = self.task("bad")
        with self.assertRaisesRegex(ValueError, "unacceptable output"):
            self.submit([replace(task, verify=reject)])
        report = schedule.validate(self.journal)
        self.assertEqual(report["attempts"], {"failed": 1})
        self.assertEqual(report["worker_status"], {"ok": 1})
        self.submit([task])
        self.assertEqual(self.journal.counts["bad"], 2)


if __name__ == "__main__":
    A = p.load(sys.argv.pop(1))
    unittest.main()
