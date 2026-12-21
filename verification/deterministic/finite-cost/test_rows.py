"""Mutation controls on the finite provider and client audit streams."""
from pathlib import Path
import runpy
import sys
import unittest

reader = runpy.run_path(str(Path(__file__).with_name("rows.py")))


class Streams(unittest.TestCase):
    def check(self, role, lines):
        reader["check"](role, ("\n".join(lines) + "\n").encode(), expected[role])

    def test_inventory(self):
        for role, lines in expected.items():
            self.check(role, lines)
            for i in range(len(lines)):
                for changed in (lines[:i] + lines[i+1:], lines[:i] + [lines[i]] + lines[i:]):
                    with self.subTest(role=role, i=i, size=len(changed)), self.assertRaises(ValueError):
                        self.check(role, changed)
        self.check("replay", expected["replay"][::-1])
        self.assertEqual([c["row"] for c in report["calls"]], [0, 8, 16, 12, 33, 26, 23, 22, 1])
        self.assertEqual(report["answer"], 20120111)

    def test_values(self):
        for role, i, old, new in [
            ("provider", 11, "push_zero", "push_one"),
            ("provider", 22, " 2 TBR", " 0 TBR"),
            ("provider", 23, "FSTBWR", "FSFSWR"),
            ("client", 4, "8:19", "8:18"),
            ("client", 4, "returns 0", "returns 1"),
            ("client", 9, "Table.release", "Table.step"),
            ("linked", 0, "sequences", "returns"),
            ("linked", 1, "two table proxies", "one table proxy"),
            ("replay", 1, "LinkedRows", "ClientRows"),
            ("replay", 2, "LiveCalls", "ClientRows"),
            ("replay", 3, "LiveInstall", "LinkedRows"),
            ("replay", 4, "ProviderRows", "ClientRows"),
        ]:
            lines = expected[role].copy()
            self.assertIn(old, lines[i])
            lines[i] = lines[i].replace(old, new)
            with self.subTest(role=role, i=i, old=old), self.assertRaises(ValueError):
                self.check(role, lines)

    def test_order(self):
        for role in ("client", "provider", "linked"):
            lines = expected[role].copy()
            lines[0], lines[1] = lines[1], lines[0]
            with self.assertRaises(ValueError):
                self.check(role, lines)


if __name__ == "__main__":
    expected, report = reader["expected"](*map(Path, sys.argv[1:]))
    unittest.main(argv=sys.argv[:1])
