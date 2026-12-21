"""Exercise declaration counts with synthetic records and rehashed changes."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bodies as b


class Bodies(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name).resolve()
        proof = self.folder / "Proof.olean"
        proof.write_bytes(b"fixture")
        self.name = str(proof)
        ty = dict(distinct=3, expanded=dict(nodes=6, depth=4, binders=1))
        val = dict(distinct=7, expanded=dict(nodes=99, depth=10, binders=3))
        self.declarations = [dict(name="call", theorem=True, type=ty, body=val),
                             dict(name="call._aux", theorem=False, type=ty, body=val)]
        self.stage = dict(command=["lean", "-j1", "--run", "Terms.lean", self.name],
                          log="terms.log", status=0)
        self.spec = dict(imports=["Program"], bytes=7, sha256=b.sha256(b"fixture").hexdigest())
        self.report = self.folder / "pair.json"

    def record(self, selected=("Proof",)):
        self.spec["constants"] = len(self.declarations)
        data = json.dumps(dict(path=self.name, declarations=self.declarations, imports=["Program"])).encode()
        (self.folder / "terms.log").write_bytes(data)
        self.stage["log_sha256"] = b.sha256(data).hexdigest()
        self.report.write_text(json.dumps(dict(case="fixture", fresh=False, acceptance=False,
                                               modules={"Proof": self.spec}, stages=[self.stage])))
        return b.read(self.report, selected)["modules"]["Proof"]

    def test_each_body(self):
        row = self.record()
        self.assertEqual(row["bodies"], dict(occurrences=198, distinctSum=14, maxDepth=10, maxBinders=3))
        self.assertEqual(row["types"]["distinctSum"], 6)
        self.assertEqual((row["values"], row["theorems"]), (2, 1))

    def test_corruption(self):
        for field, value, error in (("name", "call._aux", "duplicate"), ("body", None, "missing theorem")):
            with self.subTest(field=field):
                old = self.declarations[0].copy()
                self.declarations[0][field] = value
                with self.assertRaisesRegex(ValueError, error):
                    self.record()
                self.declarations[0] = old
        self.declarations[0]["body"]["distinct"] = True
        with self.assertRaisesRegex(ValueError, "invalid expression"):
            self.record()

    def test_owner(self):
        for selection in ([], ["Link"], ["Proof", "Proof"]):
            with self.assertRaisesRegex(ValueError, "repeated module"):
                self.record(selection)
        self.spec["bytes"] = 9
        with self.assertRaisesRegex(ValueError, "changed module"):
            self.record()
        self.stage["command"][-1] += ".other"
        with self.assertRaisesRegex(ValueError, "object path"):
            self.record()


if __name__ == "__main__":
    unittest.main()
