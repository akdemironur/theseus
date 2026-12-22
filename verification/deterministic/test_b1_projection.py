"""Synthetic command receipts and an explicit in-memory callback. No proof execution."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_projection as p


# None of these fixtures are registered in the resolver.
class Probe(p.Adapter):
    ROW = "probe"
    MEASURED, AUDIT = "Root", "Check"
    LIMITS = dict(p.n.CAP, fresh=False)

    def setup(self, root, src, slot, job):
        folder = root/job["output"]
        texts = {"Root": "import Init\n", "Check": "import Root\n"}
        system = dict(roots=[], tools={n:dict(path="/invented/"+n) for n in ("lean","clang","checker")})
        case = p.graph(folder, texts, ({}, {}), self.AUDIT)
        return folder, texts, dict(case=case, system=system, pins={}, files={}, limits=self.LIMITS,
                                   generated={m:p.cov.digest(t.encode()) for m,t in texts.items()})

    def endpoints(self, slot):
        return {"role":"Root"}

    def controls(self, slot):
        return ["synthetic"]

    def reports(self, case, slot, texts, logs):
        p.same(logs, {"Root":"", "Check":"observed\n"}, "probe report")
        return logs

    def prices(self, case, slot, texts, raw):
        return p.partition(case, texts, self.MEASURED, raw)


class Receipts(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected command")))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.subject = Probe()
        self.folder = self.root/"case"
        self.slot = dict(replay=["role"])
        self.pin = "a"*64
        self.work = self.folder/"trial/objects"
        job = dict(output="case")
        _, _, ctx = self.subject.setup(self.root, {}, self.slot, job)
        first = next(self.subject.steps(self.folder,ctx))
        self.job = dict(job, argv=first["argv"], env=first["env"])
        self.args = (self.root, {}, self.slot, self.job, self.pin)

    def emit(self, step, log):
        tag = step["name"]
        if tag.startswith("compile-"):
            Path(step["output"]).write_bytes(b"synthetic data")
        body = {
            "compile-Root": "",
            "compile-Check": "observed\n",
            "objects": f"Root\t{self.work}/Root.olean\t1\tInit\nCheck\t{self.work}/Check.olean\t1\tRoot\n",
            "closure": f"Root\t{self.work}/Root.olean\nCheck\t{self.work}/Check.olean\n",
            "replay": "replaying Root\nreplaying Check\n",
        }[tag]
        log.write(body.encode())
        return dict(userUs=2, systemUs=3, peakKiB=4, exit=0)

    def test_stamp(self):
        before = self.subject.produce(*self.args, self.emit)
        data = self.subject.check(*self.args, before)
        self.assertEqual(data["status"], "probe-projection")
        self.assertFalse(data["acceptance"])
        self.assertEqual(data["newBodyCredits"], 0)
        self.assertEqual(data["prices"]["generatedBytes"], {"Root":14,"Check":14})
        with self.assertRaises(ValueError):
            self.subject.check(*self.args, dict(before, startNs=before["endNs"]))
        with self.assertRaises(FileExistsError):
            self.subject.produce(*self.args, self.emit)

    def test_renamed_artifact(self):
        before = self.subject.produce(*self.args, self.emit)
        (self.folder/"Check.lean").write_text("import Init\n")
        with self.assertRaises(ValueError):
            self.subject.check(*self.args, before)

    def test_price_mutation(self):
        before = self.subject.produce(*self.args, self.emit)
        path = self.folder/"receipt.json"
        data = json.loads(path.read_text())
        data["prices"]["allTokens"] = 0
        path.write_text(json.dumps(data))
        with self.assertRaises(ValueError):
            self.subject.check(*self.args, dict(before, sha256=p.digest(path)))

    def test_retain_failure(self):
        def interrupted(step, log):
            result = self.emit(step,log)
            return dict(result, exit=int(step["name"]=="compile-Check"))
        with self.assertRaises(ValueError):
            self.subject.produce(*self.args, interrupted)
        self.assertFalse((self.folder/"receipt.json").exists())
        error = json.loads((self.folder/"failed.json").read_text())
        self.assertEqual(error["pending"], "compile-Check")
        self.assertEqual([ev["exit"] for ev in error["events"]], [0,1])


if __name__ == "__main__":
    unittest.main()
