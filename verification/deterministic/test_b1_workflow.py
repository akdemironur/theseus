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
                           (b.registry.SELF, b.registry.SELF), (b.current.SELF, b.current.SELF),
                           *[(p,p) for p in (b.packages.SELF, b.packages.sdk.SELF, b.consumers.SELF, b.plain.SELF, b.plain.GEN)]]:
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
        self.build_check = self.mock(b.current, "check", return_value=dict(
            build=self.build, planSha256=self.lock["snapshot"], observation=before[b.current.KEY]["sha256"]))
        self.source_check = self.mock(b.packages, "check_source", side_effect=self.installation)
        self.plain_check = self.mock(b.plain, "check_plain", side_effect=self.installation)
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

    def installation(self, root, src, slot, job, review, prior):
        order = b.packages.ORDER[slot["case"]]
        return dict(observation=prior["sha256"], target=order[-1], key=job["keys"][0], case=slot["case"],
                    installationOrder=order, includeOrders={}, normal=b.packages.NORMAL[slot["case"]],
                    claims={"a": ["M", 3, "result"]}, children=1, moduleAcknowledgements=1,
                    individuallyFresh=False, ordinaryCredits=0)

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
        self.assertEqual(set(result["prerequisites"]), set(self.obs["before"]))
        self.build_check.assert_called_once()
        self.assertEqual(self.build_check.call_args.args[2], self.jobs[b.current.KEY])
        self.assertEqual(self.build_check.call_args.args[-1]["context"]["build"], self.build)
        for reader, arm in [(self.source_check, "source-package"), (self.plain_check, "plain-lake")]:
            self.assertEqual(reader.call_count, 4)
            for call in reader.call_args_list:
                root, src, slot, job, review, prior = call.args
                self.assertEqual([root, src, review], [self.root, self.src, self.pin])
                self.assertEqual(slot["arm"], arm)
                name = "slot/" + slot["slot"]
                self.assertEqual([job, prior], [self.jobs[name], self.obs["before"][name]])
        self.checker.assert_called_once()
        with self.assertRaisesRegex(ValueError, "reused workflow directory"):
            self.proposal()

    def test_inner_failure(self):
        with patch.dict(self.build_check.return_value, planSha256="5"*64), \
                self.assertRaisesRegex(ValueError, "current build and registry"):
            self.check()
        self.source_check.assert_not_called()
        self.source_check.side_effect = ValueError("bad installed bundle")
        with self.assertRaisesRegex(ValueError, "bad installed bundle"):
            self.check()
        self.checker.assert_not_called()

    def test_comparison(self):
        for changes, reason in [({"key": "different"}, "package key"),
                                ({"claims": {"a": ["M", 4, "result"]}}, "comparison observations"),
                                ({"ordinaryCredits": 2}, "comparison observations")]:
            self.plain_check.side_effect = lambda *a: dict(self.installation(*a), **changes)
            with self.subTest(changes), self.assertRaisesRegex(ValueError, reason):
                self.check()
        self.plain_check.side_effect = ValueError("SDK changed")
        with self.assertRaisesRegex(ValueError, "SDK changed"):
            self.check()
        self.checker.assert_not_called()

    def test_installation_jobs(self):
        # All current public sources, synthetic commits and approvals. Do not call a compiler.
        import plain_lake as kit
        src = deepcopy(self.src)
        bundles = w.c.expectations("Both")
        paths = [*b.current.READERS, b.current.snap.VERSION, w.AUDIT / "check.py",
                 w.AUDIT / "occurrences.py", w.AUDIT / "Occurrences.lean"]
        for name, bundle in bundles.items():
            paths.append(b.BASE / "packages" / (name + ".json"))
            paths.extend(p for p, _ in bundle["files"] + bundle["pins"])
        for path in paths:
            src["files"][str(path)] = dict(sha256=w.digest(w.ROOT/path))
        snapshot = self.root / "other-snapshot"
        roster = dict(schema="theseus.b1-source/1", kind="git-objects", source=src, count=len(src["files"]),
                      checks={}, sourceSha256=c.digest(c.encode(src)+b"\n"))
        self.lock["snapshot"] = schedule.write(snapshot, roster)
        scope = {k: self.lock[k] for k in ("launch", "snapshot", "decisions", "gates")}
        pin = schedule.write(self.scope, dict(scope, schema="theseus.b1-scope/1"))
        jobs = b.installations(self.release, snapshot, self.scope, pin, self.root)
        self.assertEqual(list(jobs), [b.current.KEY, *self.slots])
        for k, command in jobs.items():
            self.jobs[k].update(command)
        self.review()
        result = b.approved(self.release, snapshot, self.plan, self.approval, self.pin, self.root)
        slots = result[-1]
        self.assertEqual(b.installation_jobs(self.root, src, slots), jobs)
        for k in self.slots:
            if slots[k]["arm"] != "plain-lake":
                continue
            case = slots[k]["case"]
            item, _ = b.plain.expected(src, case)
            where = self.root / jobs[k]["output"]
            where.mkdir()
            steps = b.plain.setup(item)
            digest = kit.prepare(w.ROOT, case, where / "kit")
            self.assertEqual((digest, w.snapshot(where / "kit")), steps["prepare"])
            recipe = kit.authenticate(where / "kit", digest)
            self.assertEqual(recipe, item)
            for stage in list(steps)[1:]:
                labels = kit.install(where / "kit", recipe, where / "build", stage == "add")
                self.assertEqual((json.dumps(labels), w.snapshot(where / "build")), steps[stage])
            self.assertFalse(any(where.rglob("*.olean")))
        with self.assertRaisesRegex(ValueError, "existing trial"):
            b.installations(self.release, snapshot, self.scope, pin, self.root)
        support = b.plain.support_modules()
        self.assertIn("Theseus/Declarations", support)
        self.assertFalse(any("Applications/" in name for name in support))

    def test_substitution_between_readers(self):
        def replace(*args):
            path = self.root / self.jobs[b.current.KEY]["output"] / "receipt.json"
            schedule.write(path, dict(component="other"))
            return self.installation(*args)
        self.source_check.side_effect = replace
        with self.assertRaisesRegex(ValueError, "changed prerequisite legacy/current-build"):
            self.check()
        self.checker.assert_not_called()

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
        with self.assertRaisesRegex(ValueError, "registry before installation"):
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
