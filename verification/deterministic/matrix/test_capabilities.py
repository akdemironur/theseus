"""Static controls on the public index. Never dispatch a proof or measurement job."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import capabilities as cap


class Catalog(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = cap.load()
        cls.plan = json.loads((HERE / "plan.json").read_bytes())
        cls.groups = {k: cap.read(HERE / f"capabilities-{k}.json") for k in cap.GROUPS}

    def test_matrix(self):
        data, plan = self.data, self.plan
        self.assertIs(data["credit"], False)
        self.assertEqual((len(data["rows"]), data["totals"]["plannedSlots"]), (75, 890))
        self.assertEqual([r["specification"] for r in data["rows"]], plan["rows"])
        self.assertEqual([*dict.fromkeys(r["phase"] for r in data["rows"])], list(range(14)))
        self.assertEqual(data["matrix"], sha256((HERE / "plan.json").read_bytes()).hexdigest())
        self.assertEqual(Counter(r["status"] for r in data["rows"]), data["totals"]["status"])
        counts = Counter(cell["row"] for cell in cap.phases.matrix.expand(plan)["slots"])
        for row in data["rows"]:
            self.assertEqual(counts[row["id"]], row["plannedSlots"])
            self.assertEqual(row["specification"]["applications"], [c["id"] for c in row["applications"]])
            for case in row["applications"]:
                self.assertEqual(dict(id=case["id"], **plan["cases"][case["id"]]), case)
            self.assertEqual(len(row["jobs"]), len({tuple(job.items()) for job in row["jobs"]}))

    def test_published_table(self):
        lines = (HERE / "capabilities.md").read_text().splitlines()
        anchors = sum(len(row["anchors"]) for row in self.data["rows"])
        files = len(self.data["files"])
        self.assertIn(f"The fingerprint binds {anchors} locations across {files} distinct files including", lines)
        start = lines.index("|---|---|---|---|") + 1
        expected = []
        for row in self.data["rows"]:
            guide = os.path.relpath(cap.ROOT / row["guide"], HERE)
            expected.append(f'| {row["phase"]} | [`{row["id"]}`]({guide}) | {row["status"]} | {row["result"]} |')
        self.assertEqual(lines[start:], expected)

    def test_anchors(self):
        data = self.data
        files = {}
        for path, digest in data["files"].items():
            payload = (cap.ROOT / path).read_bytes()
            self.assertEqual(sha256(payload).hexdigest(), digest)
            files[path] = payload
        for row in data["rows"]:
            self.assertIn(row["guide"], files)
            for site in row["anchors"]:
                b = files[site["file"]]
                lo, hi = site["byteStart"], site["byteEnd"]
                self.assertEqual(b[lo:hi].decode(), site["text"])
                self.assertEqual(b[:lo].count(b"\n") + 1, site["line"])

    def test_edits(self):
        for tag in ("omit", "swap", "grant", "extra", "repeat", "empty", "outside", "ambiguous"):
            groups = deepcopy(self.groups)
            rows = groups["0"]
            row = rows[0]
            if tag == "omit":
                rows.pop()
            elif tag == "swap":
                rows[:2] = rows[:2][::-1]
            elif tag == "grant":
                row["status"] = "accepted"
            elif tag == "extra":
                row["success"] = True
            elif tag == "repeat":
                row["anchors"][1] = row["anchors"][0]
            elif tag == "empty":
                row["limits"] = " "
            elif tag == "outside":
                row["guide"] = "docs/../docs/Capabilities.md"
            else:
                row["anchors"][0] = ["scripts/SourcePackage.lean", "def B"]
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                cap.join(groups)

    def test_unreviewed(self):
        def change(path):
            return cap.public_file(path) + b"\n"
        edited = cap.join(self.groups, change)
        self.assertNotEqual(cap.key(edited), cap.PIN)
        with patch.object(cap, "join", return_value=edited), self.assertRaisesRegex(ValueError, "drift"):
            cap.load()

    def test_locations(self):
        line = "theorem checked "
        payload = ("α\n" + line + ": True := trivial").encode()
        loc = cap.locate(lambda _: payload, ["example.lean", line])
        self.assertEqual((loc["line"], loc["byteStart"]), (2, 3))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            cap.locate(lambda _: payload * 2, ["example.lean", line])
        with self.assertRaisesRegex(ValueError, "missing"):
            cap.locate(lambda _: payload, ["example.lean", "theorem absent "])


if __name__ == "__main__":
    unittest.main(verbosity=2)
