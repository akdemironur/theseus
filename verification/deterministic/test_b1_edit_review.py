"""Public source bytes and synthetic review, supervisor and in-memory measurement records only."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("process")):
    import b1_edit_review as b
    import test_b1_coverage as fixture
    from test_b1_edit import observation
    from b1_edit_lake import load_warm

c = b.coverage


def window(lo, hi):
    return dict(startNs=lo, endNs=hi)


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(patch.object(subprocess, "Popen", side_effect=AssertionError("process")))
        f = fixture.Coverage
        cls.addClassCleanup(f.doClassCleanups)
        f.setUpClass()
        cls.enterClassContext(patch.object(c, "policies", return_value=f.policy))
        cls.paths = f.paths
        cls.output, cls.joins, cls.events = [f.paths[0].parent / k for k in ["run", "joins", "events"]]
        cls.output.mkdir()
        cls.joins.mkdir()
        src = deepcopy(f.source)
        for p in [b.SELF, *b.join.sources()]:
            src["files"][p] = dict(sha256=b.digest(b.ROOT/p))
        cls.plan, cls.lock = deepcopy((f.plan, f.lock))
        cls.lock["snapshot"] = fixture.write(f.paths[1], dict(schema="theseus.b1-source/1",
            kind="git-objects", count=len(src["files"]), checks={}, source=src,
            sourceSha256=c.digest(c.encode(src) + b"\n")))
        cls.owned = []
        for stage in cls.plan["stages"]:
            key = stage["jobs"][0]["keys"][0]
            if key in f.series["edit"] + f.series["reuse"]:
                job = b.base.bind(cls.output, src, f.args[0][key])
                stage["jobs"][0] = job
                cls.owned.append(job)
        cls.lock["plan"] = fixture.write(f.paths[2], cls.plan)
        cls.pin = fixture.write(f.paths[3], cls.lock)
        cls.args = (*cls.paths, cls.pin, cls.output, cls.joins, c.key(dict(joins=str(cls.joins))))
        cls.prepared = b.prepare(*cls.args)
        _, _, cls.roles, cls.policy = cls.prepared
        cls.approval = c.key(cls.policy)

    def test_binders(self):
        path = sys.path[:]
        self.assertEqual(b.edit.approved(*self.paths, self.pin), self.roles)
        self.assertEqual(path, sys.path)
        self.assertEqual(list(map(c.key, self.owned)), [r["command"] for r in self.roles])
        groups = self.policy["groups"]
        self.assertEqual([len(g["keys"]) for g in groups].count(6), 10)
        self.assertEqual([len(g["keys"]) for g in groups].count(4), 10)
        self.assertEqual(len({r["owner"] for r in self.roles}), 40)
        self.assertEqual(set(k for g in groups for k in g["keys"]), {r["key"] for r in self.roles})
        self.assertEqual(list(self.output.iterdir()) + list(self.joins.iterdir()), [])

    def test_resealed_command(self):
        plan = deepcopy(self.plan)
        job = next(s["jobs"][0] for s in plan["stages"] if s["jobs"][0] == self.owned[0])
        job["argv"][-1] = "stale"
        plan_path, review = self.events.parent/"changed", self.events.parent/"forged"
        pin = fixture.write(review, dict(self.lock, plan=fixture.write(plan_path, plan)))
        with self.assertRaisesRegex(ValueError, "reviewed slot command"):
            b.prepare(*self.paths[:2], plan_path, review, pin, *self.args[5:])

    def test_other_root(self):
        with self.assertRaisesRegex(ValueError, "separate sibling"):
            b.comparisons(self.output, self.output, self.prepared[0], self.roles, review=self.pin,
                          options=self.args[-1], snapshot=self.lock["snapshot"], checkpoint=9000)

    def test_flat_import(self):
        sentinel, path = object(), sys.path[:]
        with patch.dict(sys.modules, {"check": sentinel}):
            bound, _, _ = load_warm()
            self.assertIs(sys.modules["check"], sentinel)
            self.assertEqual(sys.path, path)
            self.assertEqual(Path(bound.__file__).resolve(), b.HERE/"warm/bound.py")

    def setUp(self):
        measured, joins = [], []
        for r in self.roles:
            start = 200*r["wave"]
            measured.append(dict(name=r["key"], command=r["command"], receipt=c.key(r),
                                 **window(start-40, start+90)))
        t = measured[-1]["endNs"]
        for spec in self.policy["groups"]:
            joins.append(dict(name=Path(spec["folder"]).name, command=spec["policy"],
                              receipt=c.key(spec), **window(t, t+20)))
            t += 20
        self.ledger = dict(schema="theseus.b1-edit-events/1", authorization=self.approval,
                           measured=measured, joins=joins, nextWave=dict(wave=self.policy["beforeWave"], startNs=t))

    def observe(self, root, src, slot, r, stdout, baseline):
        self.assertEqual(stdout, c.key(r))
        owner = c.key(r["owner"])
        self.assertEqual(baseline, None if r["owner"] == r["key"] else owner)
        start = 200*r["wave"]
        preps = [dict(mode=m, clock=window(start-30+i*10, start-20+i*10))
                 for i, m in enumerate(b.base.modes(r))]
        return dict(observation(r), supervisor=stdout, baseline=owner, clock=window(start, start+90),
                    usage=dict(outcome="passed", **window(start+1, start+89)),
                    preparation=preps, stages=[])

    def compare(self, run, joins, src, rs, obs, policy, report):
        i = [g["policy"] for g in self.policy["groups"]].index(policy)
        self.assertEqual(report, c.key(self.policy["groups"][i]))
        start = self.ledger["measured"][-1]["endNs"] + 20*i
        return dict(group=b.join.identity(rs), endNs=obs[-1]["clock"]["endNs"],
                    arms=[dict(receipt=o["supervisor"]) for o in obs], clock=window(start, start+20))

    def read(self, approval=None):
        event_pin = fixture.write(self.events, self.ledger)
        # Synthetic observations are confined to this harness. The production API opens all records.
        with patch.object(b, "prepare", return_value=self.prepared), \
             patch.object(b.base, "checked_observation", self.observe), patch.object(b.join, "verify", self.compare):
            return b.check(*self.args, approval or self.approval, self.events, event_pin)

    def test_all_records(self):
        result = self.read()
        self.assertEqual(len(result["semantic"]), 20)
        self.assertEqual(result["measured"]["baselines"], 40)
        self.assertEqual(len(result["measured"]["ledger"]), 100)
        self.assertFalse(result["acceptance"])

    def test_missing_approval(self):
        with self.assertRaisesRegex(ValueError, "comparison policy"):
            self.read(self.pin)

    def test_ledger_mutations(self):
        def bad(row):
            row["receipt"] = self.ledger["measured"][0]["receipt"]
        original = deepcopy(self.ledger)
        for op, why in [
            (lambda x: x["joins"].pop(), "coverage"),
            (lambda x: x["measured"].reverse(), "outer route"),
            (lambda x: x["joins"].reverse(), "outer route"),
            (lambda x: bad(x["joins"][0]), "duplicate outer"),
            (lambda x: x["joins"][0].update(startNs=1), "overlap"),
            (lambda x: x["measured"][0].update(endNs=x["measured"][0]["endNs"]-1), "escaped"),
            (lambda x: x["measured"][0].update(startNs=x["measured"][0]["startNs"]+15), "escaped"),
            (lambda x: x["joins"][0].update(endNs=x["joins"][0]["endNs"]-1), "escaped"),
            (lambda x: x["nextWave"].update(wave=0), "wrong barrier"),
            (lambda x: x["nextWave"].update(startNs=1), "delayed"),
            (lambda x: x.update(acceptance=True), "fields"),
        ]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                self.ledger = deepcopy(original)
                op(self.ledger)
                self.read()


if __name__ == "__main__":
    unittest.main()
