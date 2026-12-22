"""Four public handoffs using an invented Git roster and a process-free worker."""
from copy import deepcopy
import itertools
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


def audit(event, args):
    if event.startswith(("socket.", "subprocess.", "os.exec", "os.fork", "os.spawn", "os.system")):
        raise AssertionError(event)


if __name__ == "__main__":
    sys.addaudithook(audit)

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_seals as a
from transfer import test_lock as tl, test_selection as ts


def worker(job, buf, out, err):
    response = a.action(job["output"], a.decode(buf))
    out.write(a.wire(response))
    return 0


class Handoff(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.doc, self.plan = tl.proposal()
        self.pin = tl.seal(self.doc, self.plan)
        self.revision = self.doc["revision"]
        self.policy = ts.proposal()["policy"]
        self.policy["lock"] = self.doc["lock"]
        self.review = a.key("synthetic review")
        self.enterContext(patch.object(a.score.snapshot, "roster", return_value=self.plan))
        self.enterContext(patch.object(a.lock, "readers"))
        self.enterContext(patch.object(a.score.snapshot, "git", side_effect=AssertionError("git")))
        self.clock = itertools.count(10).__next__
        self.rows, self.args = {}, {}

    def request(self, stage):
        if stage == a.ENGINE:
            return dict(document=self.doc, commitment=self.pin)
        if stage == a.CONTRACTS:
            return dict(contracts=self.policy["contracts"], previous=a.key(self.policy))
        if stage == a.CLIENT:
            return dict(contracts=self.policy["contracts"], previous=a.key(self.rows[a.CONTRACTS]["event"]),
                        author=self.policy["actors"]["client"], allowed=self.doc["lock"]["visibleInputs"])
        return dict(policy=self.policy, previous=a.key(self.rows[a.CLIENT]["event"]))

    def run_to(self, until=a.PUBLICATION, invoke=worker):
        for stage in a.SEALS:
            job = dict(output=stage, keys=[stage], revision=self.revision["commit"])
            args = (self.root, job, self.review, self.request(stage), self.rows.copy(), self.revision)
            stamp = a.produce(*args, invoke, self.clock, self.clock)
            self.args[stage] = (*args, stamp)
            self.rows[stage] = a.check(*self.args[stage])
            if stage == until:
                break

    def test_score_handoff(self):
        self.assertEqual(a.commitment(self.plan, self.doc["roles"]), self.doc)
        self.run_to()
        pin = self.rows[a.PUBLICATION]["publication"]
        doc, prefix = a.gate.inputs(self.root, pin)
        self.assertEqual(doc, self.doc)
        self.assertEqual(a.s.validate_publication(prefix, a.key(self.policy), pin, self.pin)["publication"], pin)
        for i, (stage, result) in enumerate(self.rows.items()):
            folder = self.root/stage
            stamp = result["before"]
            self.assertEqual(a.raw(folder/"receipt.json"), stamp["sha256"])
            if i:
                event = prefix["events"][i-1]
                self.assertEqual(event["evidence"], stamp["sha256"])
                self.assertEqual(dict(**result["receipt"]["seal"], evidence=stamp["sha256"]), event)
            else:
                self.assertEqual(result["receipt"]["lock"], a.raw(folder/"lock.json"))
            self.assertEqual((result["acceptance"],result["transferCredit"]), (False,0))
        self.assertEqual(set(self.args[a.CLIENT][3]), {"contracts","previous","author","allowed"})
        with self.assertRaises(ValueError):
            a.gate.inputs(self.root, a.key("other"))

    def test_invalid_input(self):
        for buf in [b'{"p":1,"p":1}\n', b'{"q":2, "p":1}\n', b'{}', b'0.0\n', b'NaN\n', b'{}\n\n']:
            with self.subTest(buf=buf), self.assertRaises(ValueError):
                a.decode(buf)
        with self.assertRaises(ValueError):
            a.action(a.ENGINE, dict(document=self.doc, commitment=a.key("wrong")))
        roles = deepcopy(self.doc["roles"])
        roles["rules"]["files"].append("absent")
        with self.assertRaises(ValueError):
            a.commitment(self.plan, roles)

    def test_substitution(self):
        self.run_to()
        for stage in a.SEALS:
            root, job, review, req, prev, rev, stamp = self.args[stage]
            for i, replacement in [
                (1, dict(job, revision="d"*40)), (2, a.key("relabelled")),
                (3, dict(req, future=True)), (5, dict(rev, tree="changed")),
                (6, dict(stamp, exit=False)), (6, dict(stamp, endNs=99))]:
                args = list(self.args[stage])
                args[i] = replacement
                with self.subTest(stage=stage, i=i), self.assertRaises(ValueError):
                    a.check(*args)
            if stage != a.ENGINE:
                with self.assertRaises(ValueError):
                    a.proposal(stage, req, {}, rev)
        for stage, name in [(a.CLIENT,"author"), (a.CLIENT,"allowed"), (a.CLIENT,"previous"),
                            (a.PUBLICATION,"previous"), (a.CONTRACTS,"previous")]:
            root, job, review, req, prev, rev, stamp = self.args[stage]
            with self.subTest(stage=stage,name=name), self.assertRaises(ValueError):
                a.check(root, job, review, dict(req, **{name:a.key("other")}), prev, rev, stamp)
        wrong = deepcopy(self.args[a.CLIENT][3])
        wrong["contracts"][a.s.LIBS[0]] = a.key("different")
        with self.assertRaisesRegex(ValueError, "client contracts"):
            a.proposal(a.CLIENT, wrong, self.args[a.CLIENT][4], self.revision)
        wrong = deepcopy(self.args[a.PUBLICATION][3])
        wrong["policy"]["actors"]["client"] = "reassigned"
        with self.assertRaisesRegex(ValueError, "precommitted policy"):
            a.proposal(a.PUBLICATION, wrong, self.args[a.PUBLICATION][4], self.revision)

    def test_raw_changes(self):
        self.run_to()
        for stage in a.SEALS:
            folder = self.root/stage
            for path in sorted(folder.iterdir()):
                data = path.read_bytes()
                path.write_bytes(data+b" ")
                with self.subTest(path=path), self.assertRaises(ValueError):
                    a.check(*self.args[stage])
                path.write_bytes(data)
            (folder/"future").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "seal files"):
                a.check(*self.args[stage])

    def test_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "command failed"):
            self.run_to(a.ENGINE, lambda *args: False)
        self.assertEqual(sorted(p.name for p in (self.root/a.ENGINE).iterdir()), ["stderr","stdout"])
        with self.assertRaises(FileExistsError):
            self.run_to(a.ENGINE)

    def test_wrong_output(self):
        with self.assertRaisesRegex(ValueError, "diagnostic"):
            self.run_to(a.ENGINE, lambda *args: 0)
        self.assertFalse((self.root/a.ENGINE/"receipt.json").exists())

    def test_policy_before_publication(self):
        self.policy["script"] = a.key("different public client")
        with self.assertRaisesRegex(ValueError, "public script pin"):
            self.run_to()
        self.assertFalse((self.root/a.PUBLICATION/"prefix.json").exists())

    def test_visibility(self):
        self.run_to(a.CONTRACTS)
        wrong = dict(self.request(a.CLIENT), allowed=a.key("more than approved"))
        with self.assertRaisesRegex(ValueError, "client visibility"):
            a.proposal(a.CLIENT, wrong, self.rows, self.revision)

    def test_chronology(self):
        self.run_to()
        root, job, review, req, prev, rev, stamp = self.args[a.PUBLICATION]
        for field in ("startNs", "utcStartNs"):
            clock = dict(self.rows[a.PUBLICATION]["clock"], **{field:1})
            with self.assertRaisesRegex(ValueError, "chronology"):
                a.observation(root, job, review, req, prev, rev, clock)
        with self.assertRaisesRegex(ValueError, "prerequisite order"):
            a.proposal(a.PUBLICATION, req, dict(reversed(list(prev.items()))), rev)


if __name__ == "__main__":
    unittest.main()
