"""Public, process-free checks for the ordinary one-field reset proofs."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_reset as r
import b1_versions as v


class Reset(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")))
        cls.files = {f: Path(f).read_bytes().decode() for f in v.HEADERS}
        cls.single = [v.selected(cls.files, "B", "independent", k) for k in r.KEYS]
        cls.series = [v.selected(cls.files, "B", "chronological", k) for k in r.KEYS]

    def test_all_roots(self):
        self.assertEqual(self.single[0]["input"], self.series[0]["input"])
        for item in self.single + self.series:
            prev = self.series[1] if item == self.series[2] else None
            unit, proofs = r.material(self.files, item, prev)
            self.assertEqual(unit["source"], r.OWNER)
            self.assertEqual(set(proofs), {n+".lean" for n in r.reports(item)})
            self.assertIn("import "+unit["module"]+"\n", next(iter(proofs.values())))
            for module, names in r.reports(item).items():
                text = proofs[module+".lean"]
                self.assertEqual([l.split()[-1] for l in text.splitlines() if l.startswith("#print axioms ")],
                                 [n.split(".")[-1] for n in names])
                for n in names:
                    self.assertIn("theorem "+n.split(".")[-1]+" ", text)
                self.assertNotIn("sorry", text)

    def test_saved_slot(self):
        for item in self.single:
            main = r.material(self.files, item)[1]["InvReset.lean"]
            saved = item is self.single[2]
            self.assertIn("Replay.Parent a Pair.invB "+("3" if saved else "2")+" :=", main)
            self.assertEqual("theorem undercharged" in main, saved)
            self.assertEqual("theorem retained" in main, saved)
            self.assertEqual("Plan.Checked.use" in r.audit(item)["InvResetAudit.lean"] and
                             "Now.retained" in r.audit(item)["InvResetAudit.lean"], saved)

    def test_adjacent(self):
        _, past, now = self.series
        unit, old = r.material(self.files, past)
        self.assertEqual((unit["module"], unit["program"]), ("InvPrevious", "Pair.previous"))
        self.assertNotIn("Pair.invB", old["InvPreviousReset.lean"])
        _, new = r.material(self.files, now, past)
        self.assertIn("Past.origin a", new["InvAdjacent.lean"])
        self.assertIn("Now.replacementRule a sup", new["InvAdjacent.lean"])
        self.assertIn("Adjacent.distinctFull", new["InvResetAudit.lean"])
        for wrong in [None, now, *self.single, dict(past, input="x")]:
            with self.assertRaises(ValueError):
                r.material(self.files, now, wrong)
        with self.assertRaises(ValueError):
            r.material(self.files, self.single[2], past)

    def test_precise_inputs(self):
        for key, value in (("savedLocal", False), ("input", "stale"), ("policy", {}), ("predecessor", "x")):
            with self.assertRaises(ValueError):
                r.material(self.files, dict(self.single[2], **{key:value}))
        for f in self.files:
            stale = deepcopy(self.single[2])
            stale["files"][f] += " "
            stale["translations"][0]["digests"][r.OWNER] = r.sha256(stale["files"][r.OWNER].encode()).hexdigest()
            with self.assertRaises(ValueError):
                r.material(self.files, stale)
        with self.assertRaises(ValueError):
            r.material(self.files, v.selected(self.files, "B", "independent", "change-layout"))
        with self.assertRaises(ValueError):
            r.material(self.files, v.selected(self.files, "A", "independent", r.KEYS[1]))

    def test_output_binding(self):
        now = self.series[2]
        names = r.reports(now)["InvAdjacent"]
        text = "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names)
        self.assertEqual(names, r.output(now, "InvAdjacent", text))
        for bad in ["", text*2, text.replace("Adjacent", "Now"), text.replace("propext", "sorryAx")]:
            with self.assertRaises(ValueError):
                r.output(now, "InvAdjacent", bad)
        for mod in ["InvResetAudit", "InvReset", "InvPreviousReset", "InvB"]:
            with self.assertRaises(ValueError):
                r.output(now, mod, text)


if __name__ == "__main__":
    unittest.main()
