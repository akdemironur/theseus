"""Metadata controls. Supply a clean git archive of the frozen revision."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import predecessor as p


class Boundary(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.log = self.root / "ledger.json"
        self.log.write_text("{}")
        self.state = dict(revision=p.REVISION, attempts=[
            dict(stage=k, status="ok", path=f"{i:03}-{k}", result=dict(complete=i),
                 commands=[dict(argv=[k], settings={"LEAN_NUM_THREADS": "1"}, cwd="/trusted", wall_s=1.0)],
                 seal=dict(sha256=str(i), files=i+1))
            for i, k in enumerate(A.plan.STAGES[:p.COUNT])])

    def test_export(self):
        self.assertEqual(A.HERE, reader)
        self.assertEqual(p.export_digest(reader), p.EXPORT)
        with self.assertRaisesRegex(ValueError, "wrong original"):
            p.load(self.root)
        (self.root/"extra").symlink_to(self.log)
        with self.assertRaisesRegex(ValueError, "indirect"):
            p.export_digest(self.root)

    def test_lock(self):
        with p.lock(self.root/"lock", create=True):
            with self.assertRaises(BlockingIOError), p.lock(self.root/"lock"):
                self.fail("second writer")

    def test_drift(self):
        a = p.mapping(A, self.root, self.state)
        self.assertEqual(len(a["stages"]), 38)
        self.assertEqual(len(a["modes"]), 66)
        self.assertEqual(list(a["stages"])[-1], "fresh")
        for section, field, new in (("commands", "argv", ["skip"]),
                                    ("commands", "settings", {}), ("commands", "wall_s", 0.0),
                                    ("result", "complete", True), ("seal", "sha256", "x")):
            copy = deepcopy(self.state)
            record = copy["attempts"][1][section]
            (record[0] if section == "commands" else record)[field] = new
            b = p.mapping(A, self.root, copy)
            self.assertNotEqual(a["predecessor"], b["predecessor"])
            self.assertNotEqual(a["stages"]["fresh"]["requires"], b["stages"]["fresh"]["requires"])
        self.log.write_text("[]")
        self.assertNotEqual(a["original"], p.mapping(A, self.root, self.state)["original"])

    def test_gap(self):
        self.state["attempts"].pop(7)
        with self.assertRaisesRegex(ValueError, "prefix"):
            p.mapping(A, self.root, self.state)

    def test_earlier_handoff(self):
        for n in range(28, 39):
            trial = dict(self.state, attempts=self.state["attempts"][:n])
            if n in (32, 38):
                link = p.mapping(A, self.root, trial)
                self.assertEqual(link["inherited"], n)
                self.assertEqual(list(link["modes"]), A.plan.STAGES)
                self.assertEqual(list(link["stages"])[-1], p.BOUNDARIES[n])
            else:
                with self.assertRaisesRegex(ValueError, "prefix"):
                    p.mapping(A, self.root, trial)
            if n == 28:
                plan = p.mapping(A, self.root, trial, pilot=True)
                self.assertEqual(plan["modes"]["measurement-framework"], "original serial execution required")

    def test_wrong_plan(self):
        bad = SimpleNamespace(**vars(A.plan))
        bad.STAGES = list(reversed(bad.STAGES))
        with self.assertRaisesRegex(ValueError, "boundary"):
            p.modes(bad)

    def test_failed_and_running(self):
        self.state["attempts"].append(dict(stage="replay-20261218", status="failed", path="038-x"))
        self.assertEqual(p.mapping(A, self.root, self.state)["failed"], ["038-x"])
        self.state["attempts"][-1]["status"] = "running"
        self.log.write_bytes(p.encode(self.state))
        with self.assertRaisesRegex(ValueError, "interruption"):
            p.validate(A, self.root)

    def test_duplicate_and_nonfinite(self):
        for data in ('{"a":1,"a":2}', '{"x":Infinity}', '{"x":NaN}'):
            self.log.write_text(data)
            with self.assertRaises(ValueError):
                p.read(self.log)


if __name__ == "__main__":
    reader = Path(sys.argv.pop(1)).resolve()
    A = p.load(reader)
    unittest.main()
