"""Run focused negative controls on in-memory copies of one named receipt."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = c.inventory(args.out.resolve())
        cls.expect = c.expected(args)

    def setUp(self):
        self.data = self.files.copy()
        self.rows = json.loads(self.data["stages.json"])
        self.summary = json.loads(self.data["summary.json"])

    def reject(self, reason):
        # Keep the local commitment to the stage list valid, including the
        # duplicated proof row. A checksum-only check would miss these cases.
        self.data["stages.json"] = c.encode(self.rows)
        self.summary["stages"] = c.digest(self.data["stages.json"])
        self.summary["primary"] = next(r for r in self.rows if r["stage"] == "proof")
        self.data["summary.json"] = c.encode(self.summary)
        with self.assertRaisesRegex(ValueError, reason):
            c.validate(self.data, self.expect)

    def test_original(self):
        result = c.validate(self.files, self.expect)
        self.assertTrue(result["receipt"])
        self.assertFalse(result["acceptance"] or result["replay"])

    def test_crossed_case(self):
        record = json.loads(self.data["input.json"])
        record["recipe"]["case"] = "stress-other-01"
        self.data["input.json"] = c.encode(record)
        self.reject("changed input input.json")

    def test_environment(self):
        record = json.loads(self.data["input.json"])
        record["env"]["LEAN_PATH"] += ":another-case"
        self.data["input.json"] = c.encode(record)
        self.reject("changed input input.json")

    def test_source(self):
        self.data["Proof.lean"] += b"\n"
        self.reject("changed input Proof.lean")

    def test_extra_object(self):
        self.data["Other.olean"] = self.data["Link.olean"]
        self.reject("file inventory")

    def test_order(self):
        self.rows[0], self.rows[1] = self.rows[1], self.rows[0]
        self.reject("wrong stage or command")

    def test_flag(self):
        self.rows[2]["command"].remove("--link")
        self.reject("wrong stage or command")

    def test_truncated(self):
        self.rows.pop()
        self.reject("stage inventory")

    def test_failure_moved(self):
        self.rows[-2]["returncode"], self.rows[-1]["returncode"] = 1, 0
        self.reject("stage status audit")

    def test_timeout(self):
        self.rows[-1]["timeout"] = True
        self.reject("stage status")

    def test_no_control_failure(self):
        self.rows[-1]["returncode"] = 0
        self.reject("stage status")

    def test_include(self):
        header = self.expect[4]
        self.data["Program.lean"] = self.data["Program.lean"].replace(c.digest(self.data[header]).encode(), b"0"*64)
        self.rows[2]["artifact"] = c.digest(self.data["Program.lean"])
        self.reject("source or include hash")

    def test_translation(self):
        self.data["Program.lean"] += b"\n"
        self.rows[2].update(artifact=c.digest(self.data["Program.lean"]), bytes=len(self.data["Program.lean"]))
        self.reject("native translation")

    def test_removed_root(self):
        self.data["audit.log"] = self.data["audit.log"].split(b"\n", 1)[1]
        row = self.rows[-2]
        row["roots"].pop(0)
        row["log"] = c.digest(self.data["audit.log"])
        self.reject("roots")

    def test_axioms(self):
        self.data["audit.log"] = self.data["audit.log"].replace(b"propext", b"sorryAx", 1)
        self.rows[-2]["log"] = c.digest(self.data["audit.log"])
        self.reject("unexpected axiom")

    def test_unrelated_failure(self):
        row = self.rows[-1]
        self.data[row["stage"] + ".log"] = b"Wrong.lean:1:1: error: missing dependency\n"
        row["log"] = c.digest(self.data[row["stage"] + ".log"])
        self.reject("wrong-result diagnostic")

    def test_summary(self):
        self.summary["acceptance"] = True
        self.reject("summary mismatch")


if __name__ == "__main__":
    args = c.arguments()
    unittest.main(argv=[sys.argv[0]])
