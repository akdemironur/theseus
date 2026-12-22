"""Synthetic journals only. No tool query, Git access, worker, replay or candidate."""
from contextlib import nullcontext
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import public_score as score
import test_lock as git_fixture
import test_selection as proposal

s, d, job = score.s, score.d, score.CASE
engine_file = "Theseus/Framework/Finite.lean"


def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")


class PublicSource(unittest.TestCase):
    def test_current_sources(self):
        # Read the real registered source plan without starting any worker.
        with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected worker")), \
                score.phases.register(job):
            plan = d.c.manifest([job])
        case = plan["cases"][job]
        names = ["Finite", "FiniteAPI", "FiniteSequence", "FiniteClient", "FiniteMode",
                 "FiniteWitness", "FiniteLink", "FiniteOutcome"]
        engine = {"files": sorted("Theseus/Framework/" + n + ".lean" for n in names)}
        files = {path: dict(sha256=sha256((score.snapshot.ROOT / path).read_bytes()).hexdigest())
                 for path in plan["files"]}
        score.scope(plan, files, engine)
        self.assertTrue(set(score.phases.stack.INSPECTIONS) <= set(case["order"]))
        for path in engine["files"]:
            with self.subTest(missing=path), self.assertRaisesRegex(ValueError, "engine scope"):
                score.scope(plan, files, {"files": [f for f in engine["files"] if f != path]})


class PublicScore(unittest.TestCase):
    def setUp(self):
        deny = AssertionError("unexpected external process or worker")
        self.enterContext(patch.object(subprocess, "Popen", side_effect=deny))
        self.enterContext(patch.object(d.replay, "execute", side_effect=deny))
        self.enterContext(patch.object(score.snapshot, "git", side_effect=deny))
        self.enterContext(patch.object(score.snapshot, "disk", side_effect=deny))
        self.enterContext(patch.object(score.phases, "register", return_value=nullcontext()))
        self.out = Path(self.enterContext(TemporaryDirectory())).resolve()
        (self.out / "lock").touch()
        for folder in ("events", "jobs"):
            (self.out / folder).mkdir()

        self.review, self.git = git_fixture.proposal()
        files = self.git["source"]["files"]
        files[engine_file] = dict(files[git_fixture.ENGINE])
        reader = score.lock.TRANSFER + "public_score.py"
        files[reader] = dict(files[engine_file], bytes=len(reader), sha256=sha256(reader.encode()).hexdigest())
        self.review["roles"]["engine"]["files"] = sorted([engine_file, score.snapshot.VERSION])
        self.git["count"] = len(files)
        self.git["sourceSha256"] = sha256(score.snapshot.encoded(self.git["source"])).hexdigest()
        self.review["revision"] = score.lock.revision(self.git)
        self.lock_pin = git_fixture.seal(self.review, self.git)
        self.enterContext(patch.object(score.snapshot, "roster", return_value=self.git))
        self.enterContext(patch.object(score.snapshot, "regular", side_effect=lambda path, _:
                                     (path.relative_to(score.snapshot.ROOT).as_posix().encode(), 0o644)))
        self.doc = proposal.proposal()
        self.doc["policy"]["lock"] = self.review["lock"]
        self.doc["events"][2]["data"] = s.digest(self.doc["policy"])
        for row in self.doc["events"]:
            if row["kind"] in ("script", "instantiate"):
                row["data"]["allowed"] = self.review["lock"]["visibleInputs"]
                if row["kind"] == "instantiate":
                    client = row["data"]
            if row["kind"] == "inputs" and row["data"]["slot"] == s.CLIENT:
                row["data"]["extra"]["allowed"] = self.review["lock"]["visibleInputs"]
                row["data"]["candidate"] = s.digest(client)
        self.policy, _ = proposal.seals(self.doc)
        self.publication = s.digest(self.doc["events"][2])
        self.prefix = deepcopy(dict(policy=self.doc["policy"], events=self.doc["events"][:3]))

        order = ["Theseus.Framework.Finite", *sorted(set(score.phases.stack.GROUP) - {"LinkedRows"}),
                 "LinkedRows"]
        self.case = dict(order=order, root="LinkedRows", graph={order[0]: dict(path=engine_file)})
        pins = {engine_file: files[engine_file]["sha256"]}
        manifest = dict(schema=1, selection=[job], cases={job: self.case}, files=pins,
                        revision=d.key(pins), complete=False)
        self.enterContext(patch.object(d.c, "manifest", return_value=manifest))
        self.enterContext(patch.object(d.replay, "toolchain", return_value={"synthetic": True}))
        self.enterContext(patch.object(d.replay, "support_pins", return_value={}))
        self.plan = d.context([job], False, self.out)
        write(self.out / "manifest.json", self.plan)
        self.identity = d.key(dict(context=d.key(self.plan), case=job, stage=d.key(self.case)))
        self.result = dict(checked=order, fresh=False, closure={"fixture": True},
                           graph={name: {"constants": 1} for name in order},
                           stages=[dict(status=0, wall_s=1.25, peak_kib=31)],
                           stack=dict(rows=36, calls=list(range(9))))
        # The existing verifier owns the actual native, proof, graph and replay logs.
        # This fixture just enforces that the matching successful trial reaches it.
        self.verifier = self.enterContext(patch.object(d.replay, "verify",
                                                       return_value=deepcopy(self.result)))
        self.head, self.kinds = d.key(self.plan), []

    def append(self, kind, identity=None):
        j = len(self.kinds)
        self.kinds.append(kind)
        path = self.out / "jobs" / f"{job}.{j:04d}"
        path.mkdir()
        data = dict(name=job, index=j, identity=identity or self.identity)
        self.commit(2*j, "begin", data)
        log = f"synthetic {kind} {j}\n".encode()
        (path / "trial.log").write_bytes(log)
        result = {"failed": dict(type="ValueError", error="exit 1"),
                  "interrupted": dict(reason="no committed exit"), "ok": self.result}[kind]
        record = dict(data, result=result, seal={"trial.log": sha256(log).hexdigest()})
        self.commit(2*j+1, kind, record)
        if kind == "ok":
            modules = self.result["checked"]
            row = dict(case=job, trial=j, receipt=d.key(record), path=str(path),
                       modules=modules, fresh=False, constants=len(modules), stages=1,
                       elapsed_s=1.25, peak_kib=31, closure=d.key(self.result["closure"]))
            history = {k: self.kinds.count(k) for k in self.kinds}
            write(self.out / "index.json", dict(
                scope="public-development", revision=self.plan["revision"], context=d.key(self.plan),
                schema=1, full_panel=False, selection=[job], fresh_per_root=False, receipts=self.head,
                rows=[row], module_arguments=len(modules), distinct_modules=len(modules),
                repeated={}, history=dict(history, begin=j+1)))

    def commit(self, index, kind, data):
        rec = dict(kind=kind, data=data, time_ns=index+1, prev=self.head)
        self.head = d.key(rec)
        write(self.out / "events" / f"{index:08d}.json", rec)

    def seal(self):
        result = score.receipt(self.out, self.review, self.lock_pin, self.policy, self.publication, self.prefix)
        self.doc["events"][3] = result["event"]
        self.pin = result["event"]["evidence"]
        return result

    def check(self):
        policy, tail = proposal.seals(self.doc)
        return score.check(self.out, self.review, self.doc, self.lock_pin, policy, tail, self.pin)

    def test_early_publication(self):
        with patch.object(score.lock, "check", side_effect=AssertionError("premature public lookup")):
            for reason, mutate in [
                ("publication prefix", lambda rows: rows.append(self.doc["events"][3])),
                ("missing publication", lambda rows: rows.pop()),
                ("script seal", lambda rows: rows[1]["data"].update(allowed="9"*64)),
                ("publication prefix", lambda rows: rows[2].update(evidence="a"*64)),
            ]:
                before = deepcopy(self.prefix)
                mutate(self.prefix["events"])
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    self.seal()
                self.prefix = before
        self.assertEqual(s.validate_publication(self.prefix, self.policy, self.publication,
                                                self.lock_pin)["publication"], self.publication)
        with self.assertRaisesRegex(ValueError, "missing public-score"):
            s.validate(self.prefix, self.policy, self.publication, self.lock_pin)

    def test_success(self):
        self.append("ok")
        result = self.seal()
        self.assertEqual(self.check(), result)
        self.assertEqual(result["event"]["data"]["stack"], "recorded")
        self.assertEqual(result["attempts"], ["ok"])
        self.assertIsNone(result["inputClass"])
        self.assertEqual(result["transferCredit"], 0)
        self.verifier.assert_called_with(self.out / "jobs" / (job + ".0000"), self.case, self.plan)

    def test_failed_first_then_success_cannot_promote(self):
        self.append("failed")
        self.seal()
        self.assertEqual(self.check()["attempts"], ["failed"])
        self.verifier.assert_not_called()
        self.append("ok")
        result = self.check()
        self.assertEqual(result["event"]["data"]["stack"], "miss")
        self.assertEqual(result["attempts"], ["failed", "ok"])
        self.verifier.assert_called_with(self.out / "jobs" / (job + ".0001"), self.case, self.plan)
        self.doc["events"][3]["data"]["stack"] = "recorded"
        # Resealing the metadata alone passes the original, deliberately weaker preflight.
        self.assertEqual(s.validate(self.doc, *proposal.seals(self.doc), self.lock_pin)["stackReport"],
                         "recorded")
        with self.assertRaisesRegex(ValueError, "first public disposition"):
            self.check()

    def test_interrupted_is_a_miss(self):
        self.append("interrupted")
        self.seal()
        self.assertEqual(self.check()["event"]["data"]["stack"], "miss")

    def test_failure_identity_and_bytes(self):
        self.append("failed")
        self.seal()
        (self.out / "jobs" / (job + ".0000") / "trial.log").write_text("changed")
        with self.assertRaisesRegex(ValueError, "retained failure"):
            self.check()

    def test_different_failed_job(self):
        self.append("failed", identity="a"*64)
        with self.assertRaisesRegex(ValueError, "public begin"):
            self.seal()

    def test_changed_evidence_after_resealing(self):
        self.append("ok")
        self.seal()
        self.doc["events"][3]["evidence"] = "b"*64
        with self.assertRaisesRegex(ValueError, "public-score receipt"):
            self.check()

    def test_separate_first_pin(self):
        self.append("failed")
        self.seal()
        initial = self.pin
        self.append("ok")
        # Substitute an entirely new synthetic run whose winner is trial zero.
        self.out = Path(self.enterContext(TemporaryDirectory())).resolve()
        (self.out / "lock").touch()
        for folder in ("events", "jobs"):
            (self.out / folder).mkdir()
        self.plan = d.context([job], False, self.out)
        write(self.out / "manifest.json", self.plan)
        self.identity = d.key(dict(context=d.key(self.plan), case=job, stage=d.key(self.case)))
        self.head, self.kinds = d.key(self.plan), []
        self.append("ok")
        self.assertEqual(self.seal()["event"]["data"]["stack"], "recorded")
        self.assertNotEqual(self.pin, initial)
        self.pin = initial
        with self.assertRaisesRegex(ValueError, "changed first public receipt"):
            self.check()

    def test_fake_index_or_logs(self):
        self.append("ok")
        self.seal()
        self.verifier.return_value["stack"]["calls"].pop()
        with self.assertRaisesRegex(ValueError, "receipt finite-open"):
            self.check()
        self.verifier.return_value = self.result
        write(self.out / "index.json", {})
        with self.assertRaisesRegex(ValueError, "published stack index"):
            self.check()

    def test_wrong_status_type(self):
        self.result["stages"][0]["status"] = False
        self.verifier.return_value = self.result
        self.append("ok")
        with self.assertRaisesRegex(ValueError, "invalid public stage"):
            self.seal()

    def test_git_and_scope(self):
        files, engine = self.git["source"]["files"], self.review["roles"]["engine"]
        for why, edit in [
            ("isolated", lambda p: p.update(selection=["finite"])),
            ("incomplete", lambda p: p["cases"][job]["order"].remove("ClientRows")),
            ("stack revision", lambda p: p.update(revision="d"*64)),
            ("engine scope", lambda p: p["cases"][job]["graph"]["Theseus.Framework.Finite"].update(
                path=git_fixture.ENGINE)),
        ]:
            candidate = deepcopy(self.plan)
            edit(candidate)
            with self.subTest(reason=why), self.assertRaisesRegex(ValueError, why):
                score.scope(candidate, files, engine)
        wrong = deepcopy(self.plan)
        wrong["files"][engine_file] = "3"*64
        wrong["revision"] = d.key(wrong["files"])
        with self.assertRaisesRegex(ValueError, "stack Git input"):
            score.scope(wrong, files, engine)


if __name__ == "__main__":
    unittest.main(verbosity=2)
