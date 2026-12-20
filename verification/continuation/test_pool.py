"""Small process controls for the Linux pool. No build products or verification inputs."""
import ctypes
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_pool as pool


def probe(**changes):
    base = dict(available_kib=512*1024, cpu_slots=6, swap_total_kib=4096, swap_free_kib=4096,
                swap_in=0, swap_out=0, oom=0, psi_some=0, psi_full=0, cgroups={})
    return dict(base, **changes)


def gone(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    return False


class Workers(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory(prefix="worker-test-")
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.rows = []

    def job(self, key, code="print('ok')", deps=(), timeout=3, limit=64):
        work = self.root / key
        work.mkdir()
        for d in ("temp", "regressions"):
            (work / d).mkdir()
        env = dict(LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1",
                   TMPDIR=str(work / "temp"), EPHYRA_REGRESSIONS_DIR=str(work / "regressions"))
        return pool.Job(key, (sys.executable, "-B", "-c", code), work, env, work / "run.log",
                        timeout, limit, deps)

    def finish(self, j, row):
        self.assertTrue(gone(row["pid"]))
        self.rows.append((j.key, row["status"]))

    def run_jobs(self, jobs, **extras):
        options = dict(workers=2, reserve_mib=24, poll_s=0.02, on_finish=self.finish)
        with patch.object(pool, "memory", return_value=probe()):
            return pool.run(jobs, **dict(options, **extras))

    def test_dag_and_exclusive_logs(self):
        parent = os.getpid()
        pred = self.job("a", "import time; time.sleep(.07)")
        other = self.job("b", "import os; print(os.getpid(),os.getpgrp(),os.getsid(0))")
        final = self.job("c", deps=("a", "b"))

        def start(j):
            self.assertEqual(parent, os.getpid())
            if j == final:
                self.assertCountEqual(self.rows, [("b", "ok"), ("a", "ok")])

        s = self.run_jobs([final, pred, other], on_start=start)
        self.assertEqual(s["max_running"], 2)
        self.assertEqual(list(s["results"]), ["c", "a", "b"])
        self.assertEqual(s["pending"] + s["running"], [])
        self.assertEqual(self.rows[-1], ("c", "ok"))
        self.assertGreater(s["peak_kib"], 0)
        self.assertGreater(s["cpu_s"], 0)
        self.assertGreater(s["elapsed_s"], 0)
        self.assertEqual(other.log.read_text().split(), [str(s["results"]["b"]["pid"])] * 3)
        self.assertEqual(final.log.read_text(), "ok\n")
        json.dumps(s, allow_nan=False)

    def test_invalid(self):
        j = self.job("a")
        b = self.job("b", deps=("c",))
        c = self.job("c", deps=("b",))
        for jobs in ([], [j, j], [j, b], [b, c]):
            with self.assertRaises(ValueError):
                self.run_jobs(jobs)
        for w in [False, 0, 7]:
            with self.assertRaises(ValueError):
                self.run_jobs([j], workers=w)
        sibling = self.job("shared")
        sibling.env["TMPDIR"] = j.env["TMPDIR"]
        with self.assertRaisesRegex(ValueError, "TMPDIR"):
            self.run_jobs([j, sibling])
        j.log.write_text("keep")
        with self.assertRaises(ValueError):
            self.run_jobs([j])
        self.assertEqual(j.log.read_text(), "keep")
        self.assertEqual(self.rows, [])

    def test_failure_and_interrupted_sibling(self):
        fail = self.job("fail", "import sys; print('bad');sys.exit(3)")
        long = self.job("sleep", "import time;time.sleep(8)")
        later = self.job("blocked", deps=("fail",))
        with self.assertRaises(pool.PoolError) as info:
            self.run_jobs([long, fail, later])
        report = info.exception.summary
        self.assertCountEqual(self.rows, [("fail", "failed"), ("sleep", "interrupted")])
        self.assertEqual(report["results"]["fail"]["returncode"], 3)
        self.assertEqual(report["pending"], ["blocked"])
        self.assertFalse(later.log.exists())
        self.assertEqual(fail.log.read_text(), "bad\n")

    def test_drain_independent_sibling(self):
        fail = self.job("fail", "raise SystemExit(3)")
        slow = self.job("slow", "import time; time.sleep(.12)")
        pending = self.job("pending")
        with self.assertRaises(pool.PoolError) as info:
            self.run_jobs([fail, slow, pending], drain=True)
        self.assertEqual(info.exception.summary["pending"], ["pending"])
        self.assertCountEqual(self.rows, [("slow", "ok"), ("fail", "failed")])
        self.assertFalse(pending.log.exists())

    def test_error_in_checkpoint(self):
        def fail(j, row):
            self.finish(j, row)
            if j.key == "a":
                raise ValueError("checkpoint error")
        with self.assertRaisesRegex(pool.PoolError, "checkpoint error"):
            self.run_jobs([self.job("a"), self.job("b", "import time;time.sleep(8)")], on_finish=fail)
        self.assertEqual(self.rows, [("a", "ok"), ("b", "interrupted")])

    def test_worker_timeout_and_rss(self):
        with self.assertRaises(pool.PoolError) as info:
            self.run_jobs([self.job("timeout", "import time;time.sleep(8)", timeout=.12)])
        self.assertEqual(info.exception.summary["results"]["timeout"]["returncode"], -signal.SIGKILL)
        with self.assertRaises(pool.PoolError):
            self.run_jobs([self.job("memory", "import time;time.sleep(.3)", limit=1)])
        self.assertEqual(self.rows, [("timeout", "timeout"), ("memory", "rss")])

    def test_interrupt_descendants(self):
        child = self.job("parent", """
import os, signal, subprocess, sys, time
sub = subprocess.Popen([sys.executable, '-c', 'import time;time.sleep(6)'])
print(sub.pid, flush=True)
os.kill(os.getppid(), signal.SIGINT)
time.sleep(6)
""")
        prior = signal.getsignal(signal.SIGINT)
        with self.assertRaises(pool.PoolInterrupted) as info:
            self.run_jobs([child, self.job("later", deps=("parent",))])
        s = info.exception.summary
        self.assertEqual(signal.getsignal(signal.SIGINT), prior)
        self.assertEqual(s["signum"], signal.SIGINT)
        self.assertEqual(s["pending"], ["later"])
        self.assertTrue(gone(int(child.log.read_text())))
        self.assertEqual(self.rows, [("parent", "interrupted")])

    def test_interrupt_completed(self):
        def stop(j, row):
            self.finish(j, row)
            os.kill(os.getpid(), signal.SIGINT)
        with self.assertRaises(pool.PoolInterrupted) as info:
            self.run_jobs([self.job("a"), self.job("later", deps=("a",))], on_finish=stop)
        self.assertEqual(info.exception.summary["pending"], ["later"])
        self.assertEqual(self.rows, [("a", "ok")])

    def test_failed_group_cleanup(self):
        j = self.job("orphan", """
import subprocess,sys
sub = subprocess.Popen([sys.executable, '-c', 'import time;time.sleep(5)'])
print(sub.pid, flush=True)
""")
        with self.assertRaises(pool.PoolError) as info:
            self.run_jobs([j])
        self.assertTrue(gone(int(j.log.read_text())))
        self.assertTrue(info.exception.summary["results"]["orphan"]["stray"])
        self.assertEqual(self.rows, [("orphan", "failed")])

    def test_lock_inheritance(self):
        path = self.root / "writer"
        with path.open("xb") as lock:
            fd = lock.fileno()
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            j = self.job("fd", f"import os;print(os.fstat({fd}).st_ino)")
            self.run_jobs([j], lock_fd=fd)
            self.assertEqual(int(j.log.read_text()), path.stat().st_ino)

    def test_lock_after_killed_parent(self):
        # The test process reaps the orphaned test worker, just as init
        # would when the single writer is killed without a chance to signal.
        prctl = ctypes.CDLL(None).prctl
        old = ctypes.c_int()
        self.assertEqual(prctl(37, ctypes.byref(old), 0, 0, 0), 0)
        self.assertEqual(prctl(36, 1, 0, 0, 0), 0)
        self.addCleanup(prctl, 36, old.value, 0, 0, 0)
        job = self.job("lease", """
import os, time
from pathlib import Path
print(os.getpid(), flush=True)
deadline = time.monotonic() + 5
while not Path('release').exists() and time.monotonic() < deadline:
    time.sleep(.01)
""")
        lease = self.root / "writer"
        script = f"""
from pathlib import PosixPath
from framework_pool import Job, run
import framework_pool
framework_pool.memory = lambda: {probe()!r}
with PosixPath({str(lease)!r}).open("xb") as fd:
    run([{job!r}], workers=1, reserve_mib=24, lock_fd=fd.fileno(), on_finish=lambda *_: None)
"""
        with subprocess.Popen([sys.executable, "-B", "-c", script],
                              cwd=Path(pool.__file__).resolve().parent) as writer:
            deadline = time.monotonic() + 3
            while not (job.log.exists() and job.log.read_text().strip()):
                self.assertIsNone(writer.poll())
                self.assertLess(time.monotonic(), deadline)
                time.sleep(.01)
            pid = int(job.log.read_text())
            writer.kill()
            self.assertEqual(writer.wait(timeout=1), -signal.SIGKILL)
            with lease.open("rb") as new_writer:
                try:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(new_writer, fcntl.LOCK_EX | fcntl.LOCK_NB)
                finally:
                    (job.cwd / "release").touch()
                    self.assertEqual(os.waitpid(pid, 0), (pid, 0))
                fcntl.flock(new_writer, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def test_backpressure(self):
        jobs = [self.job("a"), self.job("b"), self.job("c")]
        readings = [probe(), probe(psi_some=1)]
        with patch.object(pool, "memory", side_effect=lambda: readings.pop(0) if readings else probe()):
            s = pool.run(jobs, workers=3, reserve_mib=400, poll_s=.02, on_finish=self.finish)
        self.assertEqual(s["max_running"], 1)
        self.assertEqual(s["throttle"]["reason"], "pressure")
        with self.assertRaisesRegex(pool.PoolError, "insufficient memory"):
            self.run_jobs([self.job("x")], reserve_mib=500)
        with self.assertRaisesRegex(pool.PoolError, "critical"):
            self.run_jobs([self.job("y")], reserve_mib=4096)
        self.assertEqual(len(self.rows), 3)
        self.assertEqual(pool._pressure(probe(), probe(swap_in=2048), 100), "swap")
        with self.assertRaisesRegex(RuntimeError, "OOM"):
            pool._pressure(probe(), probe(oom=1), 100)

    def test_initial_pressure_clears(self):
        jobs = [self.job("quiet"+str(i), "import time; time.sleep(.14)", timeout=300)
                for i in range(3)]
        readings = [probe(psi_full=.98)]
        clock = type("Clock", (), dict(monotonic=lambda: time.monotonic()*100,
                                       monotonic_ns=lambda: time.monotonic_ns()*100, sleep=time.sleep))
        with patch.object(pool, "memory", side_effect=lambda: readings.pop() if readings else probe()), \
             patch.object(pool, "time", clock):
            result = pool.run(jobs, workers=3, reserve_mib=32, poll_s=.02, on_finish=self.finish)
        self.assertEqual(result["max_running"], 3)

    def test_quiet_readmission_and_second_spike(self):
        # Actual pilot: the first sample had PSI full 0.98. That signal
        # had cleared long before subsequent jobs but admission stayed at one.
        with patch.object(pool, "memory", side_effect=[
                probe(psi_full=.98), probe(), probe(), probe(swap_out=512),
                probe(swap_out=512), probe(swap_out=512), probe(swap_out=512),
                probe(swap_out=512, psi_some=1), probe(swap_out=512, oom=1)]):
            active = pool._Pool({}, 4, 32, .08, None, None, (), True)
            slots = []
            for t in (0, 1, 4, 5, 6, 10, 11, 12):
                with patch.object(pool.time, "monotonic_ns", return_value=(1+t)*10**9):
                    active.waiting = {"probe": self.job("probe"+str(t))}
                    with patch.object(active, "start", side_effect=lambda j: active.waiting.clear()):
                        active.tick()
                slots.append(active.restricted)
            self.assertEqual(slots, [True]*6 + [False, True])
            self.assertEqual(len(active.throttle["transitions"]), 2)
            active.waiting = {"probe": self.job("end")}
            with self.assertRaisesRegex(RuntimeError, "OOM"):
                active.tick()

    def test_cgroup_limit(self):
        for k, v in {"cpu.max": "175000 100000", "memory.max": "10485760", "memory.high": "3145728",
                     "memory.current": "2097152", "memory.swap.current": "1", "memory.swap.max": "max",
                     "memory.events": "high 1\nmax 0\noom 0\noom_kill 0\n",
                     "memory.pressure": "some avg10=0.00\nfull avg10=0.00\n"}.items():
            (self.root / k).write_text(v)
        with patch.object(pool, "_control_dirs", return_value=[self.root]):
            snapshot = pool.memory()
            self.assertLessEqual(snapshot["available_kib"], 1024)
            self.assertEqual(snapshot["cpu_slots"], 1)
            (self.root / "memory.max").write_text("unknown")
            with self.assertRaises(ValueError):
                pool.memory()


if __name__ == "__main__":
    unittest.main()
