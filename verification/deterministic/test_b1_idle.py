"""Static checks on public inputs and synthetic observations."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_changes as c
import b1_idle as idle
import b1_versions as v


class Idle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(patch("subprocess.Popen", side_effect=AssertionError("process")))
        cls.files = {p: Path(p).read_bytes().decode() for p in v.HEADERS}
        cls.items = [v.selected(cls.files, "B", h, e) for h in v.HISTORIES for e in v.CASES["edit-b"]]

    def test_only_active_destructor(self):
        accepted = []
        for case in self.items:
            pair = case["history"], case["edits"][-1]
            if idle.EDIT not in case["edits"]:
                with self.assertRaises(ValueError):
                    idle.material(self.files, case)
                continue
            accepted.append(pair)
            unit, proofs = idle.material(self.files, case)
            self.assertEqual(unit["module"], "InvB")
            self.assertEqual(c.key(proofs), "117ac60e05f9e731f73292dfe3e08dc3e8b55e43ab7fff93ca1fa9b139fb5476"
                             if case["wide"] else "e6422392190b5a78216c0ebef6bde62dcf05be24c261ba2a655bf47970a8300e")
            self.assertEqual(proofs["IdleParent.lean"].count("#print axioms"), len(idle.roster(case["wide"])))
        self.assertEqual(len(accepted), 5)
        self.assertEqual(set(accepted), set(idle.PINS))

    def test_getter_edits(self):
        changed = self.items[-4:]
        self.assertEqual(len({x["input"] for x in changed}), 4)
        self.assertEqual(len({idle.PINS[x["history"], x["edits"][-1]] for x in changed}), 4)
        self.assertEqual(len({c.key(idle.material(self.files, x)[1]) for x in changed}), 1)
        for x in changed:
            text = idle.source(x["wide"])
            self.assertIn("dtor.fn = Idle.action", text)
            self.assertIn("¬Unique.Post", text)
            self.assertIn("selected.savedTailRule", text)
            self.assertNotIn("theorem observe", text)
            self.assertNotIn("theorem parent", text)

    def test_drift(self):
        case = self.items[-1]
        for key, bad in [("history", "independent"), ("edits", []), ("wide", False),
                         ("case", "edit-a"), ("savedLocal", False), ("predecessor", "0"*64),
                         ("files", self.files), ("translations", self.items[-2]["translations"])]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                idle.material(self.files, dict(case, **{key:bad}))
        files = dict(self.files)
        files[v.OWN] += " "
        with self.assertRaises(ValueError):
            idle.material(files, case)

    def test_receipt(self):
        item = self.items[-1]
        pair = item["history"], item["edits"][-1]
        with self.assertRaises(ValueError):
            idle.translation(self.files, item, "unreviewed")
        with patch.object(c, "native_text", return_value={"source":idle.PINS["independent",idle.EDIT]}):
            with self.assertRaisesRegex(ValueError, "current destructor translation"):
                idle.translation(self.files, item, "synthetic")
        with patch.object(c, "native_text", return_value={"source":idle.PINS[pair]}):
            _, proofs = idle.material(self.files, item)
            log = "".join(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                          for t in idle.roster(True))
            valid = {"IdleParent":log, "IdleAudit":""}
            result = idle.observe(self.files, item, "synthetic", proofs, valid)
            self.assertEqual((result["nullCost"], result["replacement"], result["prior"]), (8,3,"rejected"))
            for bad in [dict(valid, IdleAudit="unexpected"), dict(valid, IdleParent=log*2),
                        dict(valid, IdleParent=log.replace("propext", "sorryAx")), {"IdleParent":log}]:
                with self.assertRaises(ValueError):
                    idle.observe(self.files, item, "synthetic", proofs, bad)
            for name in proofs:
                altered = deepcopy(proofs)
                altered[name] += " "
                with self.assertRaises(ValueError):
                    idle.observe(self.files, item, "synthetic", altered, valid)

    def test_source_cut(self):
        for bad in ("a", "aab", "ba", "abb"):
            with self.assertRaises(ValueError):
                idle.omit(bad, "a", "b")


if __name__ == "__main__":
    unittest.main()
