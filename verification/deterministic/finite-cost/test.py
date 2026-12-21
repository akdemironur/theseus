"""Perturb the pinned public inputs in memory. Never build or replay."""
from argparse import ArgumentParser
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
c = runpy.run_path(str(HERE / "check.py"))
stack = runpy.run_path(str(HERE / "stack.py"))
path = c["path"]


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text, _ = c["load"](folder)
        meter = runpy.run_path(str(c["ROOT"] / c["METER"]))
        cls.clean = {p: meter["strip_comments"](s, ".lean")
                     for p, s in cls.text.items() if p.endswith(".lean")}
        cls.words = {p: [len(meter["WORD"].findall(s)) for s in t.splitlines()]
                     for p, t in cls.clean.items()}
        cls.core = runpy.run_path(str(c["ROOT"] / c["PRICES"]))["CORE"]

    def test_inventory(self):
        read = Path.read_bytes
        target = c["ROOT"] / path("FiniteClient")
        with patch.object(Path, "read_bytes", lambda p: read(p) + (b"\n" if p == target else b"")):
            with self.assertRaisesRegex(ValueError, "source pin"):
                c["load"](folder)

    def test_manual_repair(self):
        for name, before, after, problem in [
                ("StackProvider", "theorem operations", "private theorem extra : True := trivial\ntheorem operations",
                 "hidden helper"),
                ("StackModel", "def answer", "theorem law : True := trivial\ndef answer", "model helper"),
                ("FiniteClient", "theorem outer", "private def aux := 4\ntheorem outer", "helper inventory"),
                ("StackClient", "cpp_client finite", "try assumption\n  cpp_client finite", "proof site"),
                ("StackWitness", "1024", "2048", "proof site"),
                ("StackLink", "answer", "0", "proof site"),
                ("StackAudit", "#print axioms operations", "", "audit roots")]:
            f = path(name)
            with self.subTest(name), self.assertRaisesRegex(ValueError, problem):
                c["surface"](self.clean | {f: self.clean[f].replace(before, after)})

    def test_registration_and_branch(self):
        for f, addition, problem in [
                (path("FiniteMode"), 'example := "stack_size"', "stack marker"),
                ("Theseus/Framework/Reference.lean", "attribute [simp] preselected", "registration inventory"),
                ("Theseus/Frontend/Import.lean", 'private def exception := "BitStack"', "stack marker"),
                (path("FiniteClient"), "example := 20_120_111", "stack marker")]:
            with self.subTest(f), self.assertRaisesRegex(ValueError, problem):
                c["surface"](self.clean | {f: self.clean[f] + "\n" + addition})

    def test_transitive_exposure(self):
        f = path("FiniteClient")
        for mod, reason in [("StackHeader", "role imports"), ("Theseus.Framework.FiniteMode", "finite imports")]:
            with self.subTest(mod), self.assertRaisesRegex(ValueError, reason):
                c["graph"](self.clean | {f: "import " + mod + "\n" + self.clean[f]})

    def test_unpriced(self):
        for mod, from_, to, error in [("FiniteAPI", "", "", "missing charged module"),
                ("StackClient", "11:T:caller", "11:S:setup", "omitted invocation"),
                ("FiniteClient", "74:S:setup", "", "unpriced tail")]:
            sites = json.loads(self.text[c["SITES"]])
            if from_:
                sites[mod] = sites[mod].replace(from_, to)
            else:
                del sites[mod]
            with self.subTest(mod), self.assertRaisesRegex(ValueError, error):
                c["partition"](sites, self.text, self.words, self.core)

    def test_data_drift(self):
        for f, before, after, reason in [
                (path("StackModel"), ".pop,.size", ".size", "action coverage"),
                (path("StackModel"), "[true,true]", "[false,false]", "collision"),
                (path("StackModel"), "20120111", "21020111", "client answer"),
                ("@StackProgram.lean", 'name := "_Z9push_zeroRi"', 'name := "_Z8push_oneRi"', "inventory"),
                ("@StackProgram.lean", 'id := "d0"', 'id := "d100"', "body prefix"),
                ("@StackProgram.lean", '"_Z9stack_popRi"\n', '"_Z10stack_sizeRi"\n', "call order"),
                ("@StackHeader.lean", "Declarations SHA256 ", "Declarations SHA256 a", "stale translation")]:
            with self.subTest(before), self.assertRaisesRegex(ValueError, reason):
                stack["review"](self.text | {f: self.text[f].replace(before, after, 1)})

    def test_book(self):
        out = c["report"](folder)
        self.assertFalse(out["acceptance"])
        self.assertEqual(len(out["table"]["rows"]), 36)
        self.assertEqual([e["reply"] for e in out["table"]["calls"]], [1,1,1,0,2,1,0,2,0])
        self.assertEqual(out["positive"]["mechanical"], dict(lines=8, tokens=30))
        self.assertNotIn("proof", out["positive"])
        self.assertEqual(out["allReviewed"]["authored"]["tokens"], 6147)
        for key in ("lines", "tokens", "bytes", "files"):
            s, both = out["scopes"], out["pair"]
            self.assertEqual(s["allProjectLean"][key], sum(s[k][key] for k in
                             ("fixture", "finiteEngine", "otherProof", "cliOnly")))
            self.assertEqual(both["union"][key], both["provider"][key] + both["addClient"][key])
            self.assertEqual(both["union"][key], both["client"][key] + both["addProvider"][key])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("translations", type=Path)
    folder = p.parse_args().translations
    unittest.main(argv=["test.py"], verbosity=2)
