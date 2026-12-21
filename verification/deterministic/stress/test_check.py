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

    def test_profile_totals(self):
        for row in self.rows:
            if "sampled_hb" not in row:
                continue
            name = row["stage"]
            with self.subTest(stage=name, field="sampled_hb"):
                old = row["sampled_hb"]
                row["sampled_hb"] = old + 1
                self.reject("sampled heartbeats " + name)
                row["sampled_hb"] = old
            with self.subTest(stage=name, field="self_seconds"):
                times = row["self_seconds"]
                key = next(iter(times))
                old = times[key]
                times[key] = old + 1
                self.reject("profile self times " + name)
                times[key] = old

    def test_rehashed_trace(self):
        trace = json.loads(self.data["proof.json"])
        for thread in trace["threads"]:
            weights = thread["samples"]["weight"]
            weights[:] = [2 * w for w in weights]
        self.data["proof.json"] = c.encode(trace)
        row = next(r for r in self.rows if r["stage"] == "proof")
        row["heartbeat_profile"] = c.digest(self.data["proof.json"])
        self.reject("sampled heartbeats proof")

    def test_rehashed_log(self):
        self.data["link.log"] += b"\n\textra task 1ms\n"
        row = next(r for r in self.rows if r["stage"] == "link")
        row["log"] = c.digest(self.data["link.log"])
        self.reject("profile self times link")

    def test_invalid_parent(self):
        trace = json.loads(self.data["proof.json"])
        stack = next(t["stackTable"] for t in trace["threads"] if t["stackTable"]["length"])
        stack["prefix"][0] = -1
        self.data["proof.json"] = c.encode(trace)
        row = next(r for r in self.rows if r["stage"] == "proof")
        row["heartbeat_profile"] = c.digest(self.data["proof.json"])
        self.reject("profile index")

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

    def test_shifted_error(self):
        row = self.rows[-1]
        path = row["stage"] + ".log"
        file, line, col, rest = self.data[path].split(b":", 3)
        self.assertEqual(file, b"Wrong.lean")
        self.data[path] = b":".join([file, line, str(int(col)+1).encode(), rest])
        row["log"] = c.digest(self.data[path])
        self.reject("wrong-result diagnostic")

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
