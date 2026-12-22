"""Check signed parent selection and report boundaries with no importer or compiler."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_count as parent
import b1_versions as v


class Signed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(patch.object(subprocess, "Popen", side_effect=AssertionError("no commands")))
        files = {p: Path(p).read_bytes().decode() for p in v.HEADERS}
        cls.cases = {(h, e): v.selected(files, "A", h, e)
                     for h in v.HISTORIES for e in v.CASES["edit-a"]}

    def test_full_histories(self):
        self.assertEqual(len(self.cases), 22)
        totals = [0, 0]
        for (history, edit), row in self.cases.items():
            broken = "same-signature-operator" in row["edits"]
            totals[broken] += 1
            docs = parent.sources(row)
            self.assertEqual(list(docs), [m + ".lean" for m in parent.roster(row)])
            self.assertEqual(list(docs)[1], "InvChanged.lean" if broken else "InvObject.lean")
            self.assertIn("checked.implementation", docs["InvCount.lean"])
            self.assertIn("checkModules env", docs["InvCountAudit.lean"])
            self.assertIn("Ready.increment", docs["InvCountAudit.lean"])
            for s in docs.values():
                self.assertFalse(any(tag in s for tag in ("INDEPENDENT", "TRACE", "BODY", "sorry")))
            if broken:
                self.assertIn("theorem counterexample", docs["InvChanged.lean"])
                self.assertEqual("theorem hidden" in docs["InvChanged.lean"], history == "independent")
                self.assertIn("Broken.returned", docs["InvCountAudit.lean"])
            else:
                obj = docs["InvObject.lean"]
                self.assertIn("accepted.implementation", obj)
                self.assertIn("theorem witness", obj)
                self.assertEqual("guardTrace : ¬ Plan.Matches" in obj, "move-site" in row["edits"])
        self.assertEqual(totals, [12, 10])

    def test_uniform_update(self):
        rows = [self.cases["independent", e] for e in ("rename-binder", "move-site", "reachable-definition")]
        # The selected body determines the update. The proof template does
        # not choose the operational rule based on the supplied edit label.
        parts = [parent.sources(r) for r in rows]
        self.assertEqual(len({d["InvCount.lean"] for d in parts}), 1)
        self.assertEqual(len({d["InvObject.lean"].split("theorem changed")[0] for d in parts}), 1)
        self.assertIn("let opcode", parts[-1]["InvObject.lean"])

    def test_bad_roles(self):
        for key in ("case", "unit"):
            bad = deepcopy(self.cases["independent", "move-site"])
            if key == "case":
                bad["case"] = "edit-b"
            else:
                bad["translations"][0]["module"] = "InvAB"
            with self.assertRaises(ValueError):
                parent.sources(bad)

    def test_observations(self):
        for row in self.cases.values():
            for mod, roots in parent.roster(row).items():
                lines = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in roots]
                text = "".join(lines)
                self.assertEqual(parent.output(row, mod, text), roots)
                corrupt = [text + "extra\n"]
                if lines:
                    corrupt.extend(["".join(lines[1:]), "".join(reversed(lines)),
                                    text.replace("Quot.sound", "sorryAx"), text + lines[0]])
                for fake in corrupt:
                    with self.assertRaises(ValueError):
                        parent.output(row, mod, fake)


if __name__ == "__main__":
    unittest.main()
