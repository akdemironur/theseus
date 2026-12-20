"""Synthetic receipt checks only. No commands or solver workloads."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import schedule


ID = "a" * 32
CG = "/sys/fs/cgroup/example"


def sample():
    return dict(mem_available_kib=7000*1024, available_kib=6140*1024,
                cpu_slots=8, swap_total_kib=50, swap_free_kib=30,
                swap_in=120, swap_out=30, oom=0, psi_some=.01, psi_full=.01,
                cgroups={CG: dict(current=4*2**20, high=8192*2**20, maximum=6144*2**20,
                                  swap=1, swap_max=None,
                                  events=dict(high=0, max=0, oom=0, oom_kill=0))})


def batch():
    common = dict(batch=ID, workers=2, reserve_mib=3072, label="fixture")
    a = dict(key="a", pid=11, status="ok", returncode=0, samples=5, cpu_s=2.0,
             wall_s=3.0, peak_kib=700, stray=False)
    b = dict(a, key="b", pid=12, samples=3, cpu_s=.5, wall_s=2.0, peak_kib=300)
    done = {("a", 0): dict(kind="ok", result=dict(common, metrics=a, started_ns=10**9, coverage=True)),
            ("b", 1): dict(kind="ok", result=dict(common, metrics=b, started_ns=2*10**9, coverage=True)),
            ("serial", 0): dict(kind="ok", result={"link": 3})}
    stats = dict(workers=2, max_running=2, reserve_mib=3072, poll_s=.08, samples=6,
                 elapsed_s=4.0, cpu_s=2.5, sum_wall_s=5.0, peak_kib=850, worker_utilization=5/8,
                 avg_cpus=2.5/4, min_available_kib=6140*1024, first=sample(), last=sample(),
                 throttle=None, signum=None, pending=[], running=[], results=dict(a=a.copy(), b=b.copy()))
    event = dict(label="fixture", batch=ID, jobs={"a": 0, "b": 1}, stats=stats)
    return SimpleNamespace(history=Counter(pool=1, ok=3), finished=done, scheduling=[event])


class Schedule(unittest.TestCase):
    def test_ok_reordered(self):
        j = batch()
        result = schedule.validate(j)
        self.assertEqual((result["measured_workers"], result["reports"], result["missing_reports"]),
                         (2, 1, []))
        self.assertEqual((result["reported_elapsed_s"], result["sum_wall_s"]), (4, 5))
        j.finished = dict(reversed(j.finished.items()))
        j.scheduling = json.loads(json.dumps(j.scheduling, sort_keys=True))
        self.assertEqual(schedule.validate(j), result)

    def test_no_batch_receipt(self):
        j = batch()
        j.scheduling.clear()
        j.history["pool"] = 0
        j.finished["c", 0] = dict(kind="interrupted", result=dict(reason="no committed exit"))
        j.history["interrupted"] = 1
        r = schedule.validate(j)
        self.assertEqual((r["cpu_s"], r["max_running"], r["reported_elapsed_s"]), (2.5, 0, 0))
        self.assertEqual(r["missing_reports"], [ID])

    def test_pending_and_interrupted(self):
        j = batch()
        j.finished["c", 0] = dict(kind="interrupted", result=dict(
            label="fixture", batch=ID, workers=2, reserve_mib=3072,
            reason="no terminal worker receipt", launched=False))
        event = j.scheduling[0]
        event["jobs"]["c"] = 0
        event["stats"].update(pending=["c"], signum=2)
        b = j.finished["b", 1]
        b["kind"] = "interrupted"
        del b["result"]["coverage"]
        for r in (b["result"]["metrics"], event["stats"]["results"]["b"]):
            r.update(status="interrupted", returncode=-9)
        j.history.update(ok=-1, interrupted=2)
        self.assertEqual(schedule.validate(j)["worker_status"], dict(ok=1, interrupted=1))
        event["stats"]["pending"] = []
        self.assertRaises(ValueError, schedule.validate, j)

    def test_callback_failure(self):
        j = batch()
        b = j.finished["b", 1]
        b["kind"] = "failed"
        del b["result"]["coverage"]
        b["result"]["error"] = "inspection failed"
        j.history.update(ok=-1, failed=1)
        self.assertEqual(schedule.validate(j)["worker_status"]["ok"], 2)
        self.assertEqual(schedule.validate(j)["attempts"]["failed"], 1)
        del b["result"]["error"]
        self.assertRaises(ValueError, schedule.validate, j)

    def test_prelaunch_abort(self):
        j = batch()
        for name, idx in [("a", 0), ("b", 1)]:
            j.finished[name, idx] = dict(kind="interrupted", result=dict(
                label="fixture", batch=ID, workers=2, reserve_mib=3072, launched=False,
                reason="no terminal worker receipt"))
        j.history.update(ok=-2, interrupted=2)
        s = j.scheduling[0]["stats"]
        s.update(first=None, last=None, min_available_kib=None, throttle=None, max_running=0,
                 pending=["b", "a"], samples=0, worker_utilization=0., avg_cpus=0.,
                 sum_wall_s=0, cpu_s=0, peak_kib=0, results={})
        self.assertEqual(schedule.validate(j)["without_metrics"], 2)
        del s["last"]
        self.assertRaises(ValueError, schedule.validate, j)

    def test_assignment(self):
        for field, value in (("batch", "f"*32), ("label", "other"),
                             ("jobs", {"a": 0, "b": 0}), ("jobs", {"a": 0, "b": True})):
            with self.subTest(field=field):
                j = batch()
                j.scheduling[0][field] = value
                self.assertRaises(ValueError, schedule.validate, j)
        j = batch()
        j.scheduling.append(deepcopy(j.scheduling[0]))
        j.history["pool"] += 1
        self.assertRaises(ValueError, schedule.validate, j)

    def test_resource_drift(self):
        for field, value in (("workers", 3), ("poll_s", .1), ("reserve_mib", 4096),
                             ("max_running", 1), ("elapsed_s", 1), ("cpu_s", 3),
                             ("peak_kib", 300), ("peak_kib", 1400), ("samples", True),
                             ("avg_cpus", .2), ("worker_utilization", .1), ("sum_wall_s", 6),
                             ("min_available_kib", 30*2**20), ("running", ["a"]),
                             ("pending", ["b"]), ("signum", 6)):
            with self.subTest(field=field, value=value):
                j = batch()
                j.scheduling[0]["stats"][field] = value
                self.assertRaises(ValueError, schedule.validate, j)

    def test_worker_drift(self):
        for field, value in (("returncode", False), ("key", "z"), ("pid", 12), ("stray", True),
                             ("status", "interrupted"), ("peak_kib", 3), ("wall_s", False),
                             ("samples", -1), ("cpu_s", .2)):
            with self.subTest(field=field):
                j = batch()
                j.scheduling[0]["stats"]["results"]["a"][field] = value
                self.assertRaises(ValueError, schedule.validate, j)
        j = batch()
        j.finished["a", 0]["result"]["started_ns"] += 6*10**9
        self.assertRaises(ValueError, schedule.validate, j)

    def test_renewed_pressure(self):
        s = batch().scheduling[0]["stats"]
        s.update(elapsed_s=10., samples=120)
        first = s["first"]
        first["psi_full"] = 2
        transition = dict(quiet=dict(sample=10, observed=sample(), at_ns=10**9),
                          resumed=dict(sample=75, observed=sample(), at_ns=6200000000))
        again = dict(sample=115, at_ns=9000000000, observed=sample(), reason="swap")
        again["observed"]["swap_out"] += 512
        s["throttle"] = dict(reason="pressure", observed=first, sample=1, at_ns=1,
                             transitions=[transition, again])
        schedule.sampling(s)
        for field, value in [("at_ns", 5900000000), ("sample", 10), ("observed", first)]:
            broken = deepcopy(s)
            broken["throttle"]["transitions"][0]["resumed"][field] = value
            self.assertRaises(ValueError, schedule.sampling, broken)
        with self.assertRaisesRegex(ValueError, "throttled start"):
            schedule.sampling(s, [(10**9, 1), (2*10**9, 1)])
        schedule.sampling(s, [(10**9, 1), (7*10**9, 1)])
        for name in ("quiet", "resumed"):
            broken = deepcopy(s)
            broken["throttle"]["transitions"][0][name]["observed"]["oom"] += 1
            self.assertRaisesRegex(ValueError, "host OOM", schedule.sampling, broken)
        again["reason"] = "cgroup"
        self.assertRaises(ValueError, schedule.sampling, s)
        del s["throttle"]["transitions"]
        self.assertRaises(ValueError, schedule.sampling, s, [(1, 1), (2, 1)])

    def test_pressure(self):
        for why in ["pressure", "swap", "cgroup", "reserve"]:
            with self.subTest(reason=why):
                j = batch()
                s = j.scheduling[0]["stats"]
                observed = sample()
                if why == "pressure":
                    observed["psi_full"] = .2
                if why == "swap":
                    observed["swap_in"] += 512
                if why == "cgroup":
                    observed["cgroups"][CG]["events"]["high"] += 1
                if why == "reserve":
                    observed["mem_available_kib"] = observed["available_kib"] = 3000*1024
                    s["min_available_kib"] = observed["available_kib"]
                s["throttle"] = dict(reason=why, observed=observed, sample=4, at_ns=3000000000)
                self.assertEqual(schedule.validate(j)["throttled"], 1)
                s["throttle"]["reason"] = "other"
                self.assertRaises(ValueError, schedule.validate, j)
        j = batch()
        j.scheduling[0]["stats"]["last"]["cgroups"][CG]["current"] *= 3
        self.assertRaises(ValueError, schedule.validate, j)


if __name__ == "__main__":
    unittest.main()
