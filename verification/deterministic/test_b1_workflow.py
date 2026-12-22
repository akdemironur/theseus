"""Synthetic plan and observations. No Git, package, proof, replay or reader subprocesses."""
from copy import deepcopy
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_workflow as b
from b1_workflow import coverage as c, workflow as w
import test_b1_coverage as schedule
from development import test_workflow as synthetic


class Controller(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        for guard in [patch.object(subprocess, "Popen", side_effect=AssertionError("process")),
                      patch.object(w, "execute", side_effect=AssertionError("producer"))]:
            guard.start()
            cls.addClassCleanup(guard.stop)
        # Share the invented 66-name release, never the released plan or any trial.
        f = schedule.Coverage
        cls.addClassCleanup(f.doClassCleanups)
        f.setUpClass()
        stub = patch.object(c, "policies", return_value=f.policy)
        stub.start()
        cls.addClassCleanup(stub.stop)
        cls.src = deepcopy(f.source)
        for name, path in [(b.SELF, Path(b.__file__)), (w.SELF, w.SELF),
                           (b.registry.SELF, b.registry.SELF)]:
            cls.src["files"][str(name)] = dict(sha256=w.digest(path))
        cls.keys = f.series["workflow"]
        cls.slots = f.series["packages"]
        cls.release, cls.snapshot, cls.plan, cls.approval = f.paths
        cls.template = deepcopy(f.lock)
        cls.template["snapshot"] = schedule.write(cls.snapshot, dict(schema="theseus.b1-source/1",
            kind="git-objects", source=cls.src, count=len(cls.src["files"]), checks={},
            sourceSha256=c.digest(c.encode(cls.src) + b"\n")))

    def mock(self, obj, name, **kw):
        p = patch.object(obj, name, **kw)
        self.addCleanup(p.stop)
        return p.start()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.scope = self.root / "scope"
        self.lock = deepcopy(self.template)
        scope = {k: self.lock[k] for k in ("launch", "snapshot", "decisions", "gates")}
        self.scope_pin = schedule.write(self.scope, dict(scope, schema="theseus.b1-scope/1"))
        self.mock(w, "environment", return_value={"LEAN_NUM_THREADS": "1"})
        self.job = self.proposal()
        self.ordered = deepcopy(schedule.Coverage.plan)
        self.jobs = {k: stage["jobs"][0] for stage in self.ordered["stages"]
                     for k in stage["jobs"][0]["keys"]}
        self.jobs[self.keys[0]].update(self.job)
        reg = self.jobs["registry"]
        reg["argv"] = [sys.executable, "-IB", b.registry.SELF, "run", str(self.root / reg["output"]),
                       str(self.root / "expected"), "--plan-sha256", self.lock["snapshot"],
                       "--expected-sha256", "a"*64]
        self.review()
        self.folder = self.root / b.OUTPUT
        self.out = self.folder / "trial"
        self.out.mkdir(parents=True)
        before = {}
        self.build = dict(tools={"lean": "1"*64}, objectsSha256="2"*64)
        for i, name in enumerate(["legacy/current-build", "registry", *self.slots], 1):
            step = self.jobs[name]
            path = self.root / step["output"]
            path.mkdir()
            record = dict(component=name, start=i*10+1, end=i*10+2)
            if name == "registry":
                record.update(review=str(self.root / "expected"), expectedSha256="a"*64,
                              context=dict(build=self.build))
            sha = schedule.write(path / "receipt.json", record)
            before[name] = dict(command=c.key(step), startNs=i*10, endNs=i*10+5, exit=0, sha256=sha)
        self.registry = self.mock(b.registry, "stage", return_value=before["registry"]["sha256"])
        self.context = dict(revision=self.src["commit"], tree=self.src["tree"],
                            directory=str(self.out), cwd=str(w.ROOT), schema=w.SCHEMA,
                            inputs={str(w.SELF): w.digest(w.SELF)}, tools=self.build["tools"].copy(),
                            environment=self.job["env"], steps=w.commands(self.out / "data", ["/fixture"]))
        self.mock(w, "context", return_value=self.context)
        self.assertEqual([r["name"] for r in self.context["steps"]], synthetic.ORDER)
        self.docs = synthetic.fixtures(self.out / "data")
        rows = []
        for i, step in enumerate(self.context["steps"]):
            name = step["name"]
            log = self.out / "log" / name
            log.mkdir(parents=True)
            raw = dict(startNs=1001+i*5, endNs=1002+i*5, command=step)
            schedule.write(log / "result.json", raw)
            rows.append(dict(name=name, receipt=w.key(raw), wallNs=1))
        self.verdict = dict(schema=w.SCHEMA, scope="public-development", acceptance=False,
                            revision=self.src["commit"], manifest=w.key(self.context), stages=rows,
                            comparison=w.crosscheck(self.out / "data", self.docs), newBodyCredits=0)
        schedule.write(self.out / "manifest.json", self.context)
        schedule.write(self.out / "index.json", self.verdict)
        (self.folder / "stdout").write_text(json.dumps(self.verdict, sort_keys=True, indent=2) + "\n")
        (self.folder / "stderr").write_text("".join("Starting " + s + "\n" for s in synthetic.ORDER))
        self.checker = self.mock(w, "verify", side_effect=self.data_check)
        self.obs = dict(schema=b.SCHEMA, command=c.key(self.job), cwd=str(w.ROOT), startNs=1000, endNs=1200,
                        exit=0, before=before, stdout=w.digest(self.folder / "stdout"),
                        stderr=w.digest(self.folder / "stderr"), index=w.digest(self.out / "index.json"),
                        manifest=w.digest(self.out / "manifest.json"))

    def proposal(self):
        return b.propose(self.release, self.snapshot, self.scope, self.scope_pin, self.root)

    def review(self):
        self.lock["plan"] = schedule.write(self.plan, self.ordered)
        self.pin = schedule.write(self.approval, self.lock)

    def data_check(self, folder, plan, complete):
        self.assertEqual((folder, plan, complete), (self.out, self.context, True))
        return dict(self.verdict, comparison=w.crosscheck(self.out / "data", self.docs))

    def check(self):
        pin = schedule.write(self.folder / "receipt.json", dict(self.obs, review=self.pin))
        return b.check(self.release, self.snapshot, self.plan, self.approval, self.pin, self.root, pin)

    def test_receipt(self):
        result = self.check()
        self.assertEqual([a["key"] for a in result["arms"]], self.keys)
        self.assertEqual(result["arms"][1]["stages"], ["rebuild"])
        self.assertEqual([s for a in result["arms"] for s in a["stages"]] + result["shared"], synthetic.ORDER)
        self.assertIn("read-relink", result["shared"])
        self.assertIs(result["acceptance"], False)
        self.assertEqual(result["newBodyCredits"], 0)
        self.assertEqual(self.registry.call_args.args[-1], self.obs["before"]["registry"]["sha256"])
        self.checker.assert_called_once()
        with self.assertRaisesRegex(ValueError, "reused workflow directory"):
            self.proposal()

    def test_routes(self):
        job = self.jobs[self.keys[0]]
        for change, reason in [({"keys": self.keys[::-1]}, "reordered job"),
                               ({"argv": ["example"]}, "workflow route"),
                               ({"env": {"LEAN_NUM_THREADS": "2"}}, "workflow route"),
                               ({"output": "different"}, "workflow route")]:
            with self.subTest(change), patch.dict(job, change), self.assertRaisesRegex(ValueError, reason):
                self.review()
                self.check()
        self.checker.assert_not_called()

    def test_prerequisites(self):
        previous = self.obs["before"]
        with patch.dict(previous, {}, clear=True), self.assertRaisesRegex(ValueError, "predecessor keys"):
            self.check()
        for field, val in (("exit", False), ("sha256", "0"*64), ("command", "1"*64), ("endNs", 3000)):
            with self.subTest(field), patch.dict(previous[self.slots[-1]], {field: val}), \
                    self.assertRaisesRegex(ValueError, "predecessor"):
                self.check()
        with patch.dict(self.context["tools"], lean="0"*64), self.assertRaisesRegex(ValueError, "build tool"):
            self.check()
        with patch.dict(self.context, tree="4"*40), self.assertRaisesRegex(ValueError, "controller context"):
            self.check()
        self.checker.assert_not_called()

    def test_expectation(self):
        # Even an internally consistent replacement must match the review issued before the run.
        reg = self.root / self.jobs["registry"]["output"] / "receipt.json"
        fresh = schedule.write(reg, dict(w.read(reg), expectedSha256="e"*64))
        self.registry.return_value = self.obs["before"]["registry"]["sha256"] = fresh
        with self.assertRaisesRegex(ValueError, "reviewed registry command"):
            self.check()
        self.registry.assert_not_called()

    def test_barrier(self):
        waves = self.ordered["stages"]
        i, = [i for i, s in enumerate(waves) if s["jobs"][0] is self.jobs["registry"]]
        late = waves.pop(i)
        waves.insert(next(i for i, s in enumerate(waves) if s["jobs"][0] is self.jobs[self.keys[0]]) + 1,
                     late)
        self.review()
        with self.assertRaisesRegex(ValueError, "missing prerequisite barrier"):
            self.check()
        self.registry.assert_not_called()

    def test_alias(self):
        alias = self.root / "alias"
        alias.symlink_to(self.root, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "external job root"):
            b.propose(self.release, self.snapshot, self.scope, self.scope_pin, alias)
        stream = self.folder / "stderr"
        stream.rename(self.root / "copy")
        stream.symlink_to(self.root / "copy")
        with self.assertRaisesRegex(ValueError, "indirect path"):
            self.check()
        self.checker.assert_not_called()

    def test_resealed_manifest_and_index(self):
        for name in ("manifest", "index"):
            path = self.out / (name + ".json")
            raw = path.read_bytes()
            self.obs[name] = schedule.write(path, dict(w.read(path), revision="0"*40))
            with self.subTest(name), self.assertRaisesRegex(ValueError, "controller " + name):
                self.check()
            path.write_bytes(raw)
            self.obs[name] = w.digest(path)

    def test_pin_change(self):
        def replacing(*args, **kwargs):
            (self.folder / "receipt.json").write_text("{}")
            return self.data_check(*args, **kwargs)
        self.checker.side_effect = replacing
        with self.assertRaisesRegex(ValueError, "receipt during check"):
            self.check()

    def test_duplicate(self):
        first, second = self.slots[:2]
        one, two = [self.root / self.jobs[k]["output"] / "receipt.json" for k in (first, second)]
        two.write_bytes(one.read_bytes())
        self.obs["before"][second]["sha256"] = w.digest(two)
        with self.assertRaisesRegex(ValueError, "repeated predecessor"):
            self.check()

    def test_receipts(self):
        for field, val in (("exit", False), ("stdout", "0"*64), ("manifest", "0"*64), ("index", "1"*64)):
            with self.subTest(field), patch.dict(self.obs, {field: val}), self.assertRaisesRegex(ValueError, "outer"):
                self.check()
        with patch.dict(self.obs, startNs=1010), self.assertRaisesRegex(ValueError, "child outside"):
            self.check()
        with patch.dict(self.verdict, acceptance=True), self.assertRaisesRegex(ValueError, "credit"):
            self.check()
        (self.folder / "extra").touch()
        with self.assertRaisesRegex(ValueError, "outer inventory"):
            self.check()

    def test_busy(self):
        fd = os.open(self.out, os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with self.assertRaises(BlockingIOError):
                self.check()
            self.checker.assert_not_called()
        finally:
            os.close(fd)

    def test_missing_comparator(self):
        with patch.dict(self.docs["relink"]["rebuild"], directory="old"), \
                self.assertRaisesRegex(ValueError, "separate full verification"):
            self.check()
        with patch.dict(self.docs["projected"], initialBeforeRelink=False), \
                self.assertRaisesRegex(ValueError, "original before edit"):
            self.check()
        with patch.dict(self.docs["test_projected"], rejected={}), \
                self.assertRaisesRegex(ValueError, "projection controls"):
            self.check()

    def test_contradictory_stream(self):
        (self.folder / "stdout").write_bytes(b"{}\n")
        self.obs["stdout"] = w.digest(self.folder / "stdout")
        with self.assertRaisesRegex(ValueError, "workflow streams"):
            self.check()


if __name__ == "__main__":
    unittest.main(verbosity=2)
