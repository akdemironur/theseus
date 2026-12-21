"""Controls for projection identity, positive prices and live PublicEntry records."""
from pathlib import Path
import runpy
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
audit = runpy.run_path(str(HERE / "public_rows.py"))
cost = runpy.run_path(str(HERE / "public_cost.py"))


class Public(unittest.TestCase):
    def test_route(self):
        self.assertEqual([c["row"] for c in info["trace"]["calls"]], [0, 8, 16, 12, 33, 26, 23, 22, 1])
        self.assertEqual(info["trace"]["answer"], 20120111)
        self.assertEqual(len(lines["replay"]), 7)
        for role, block in lines.items():
            def verify(changed):
                check(role, ("\n".join(changed) + "\n").encode(), block)
            verify(block)
            for i, line in enumerate(block):
                for copy in ([], [line, line]):
                    with self.subTest(role=role, line=i, copies=len(copy)), self.assertRaises(ValueError):
                        verify(block[:i] + copy + block[i+1:])
        for role, original, replacement in [
            ("outcome", "StackCase.classified", "BitStack.classified"),
            ("outcome", "BitStack.witness", "StackCase.witness"),
            ("client", "StackCase.caller", "BitStack.caller"),
            ("client", "8:19", "8:18"),
            ("linked", "StackCase.linked", "BitStack.linked"),
            ("replay", "PublicInstall", "LinkedRows"),
        ]:
            stream = ("\n".join(lines[role]) + "\n")
            self.assertIn(original, stream)
            with self.subTest(role=role, old=original), self.assertRaisesRegex(ValueError, role):
                check(role, stream.replace(original, replacement).encode(), lines[role])

    def test_price(self):
        price = info["comparison"]
        self.assertFalse(price["acceptance"])
        self.assertEqual(price["sharedDeduction"], 0)
        for scope, totals in [("oldPositiveWithSupport", [4368, 6466, 7014]),
                              ("positiveWithSupport", [4447, 6631, 7216]), ("delta", [79, 165, 202])]:
            self.assertEqual([price[scope][k]["tokens"] for k in ("mechanical", "authored", "total")], totals)
        self.assertEqual(price["projection"]["StackBody"]["tokens"], 3433)
        self.assertEqual(price["projection"]["StackBody"]["sha256"], info["trace"]["entry"])

    def test_body(self):
        original = body.read_bytes()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "StackBody.lean"
            for changed in (entry.read_bytes(), original.replace(b"stack_pop", b"stack_top"), original + b"\n"):
                self.assertNotEqual(original, changed)
                path.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, "projection differs"):
                    cost["report"](native, entry, path)

    def test_marks(self):
        key = next(iter(cost["ADDED"]))
        pin, marks = cost["ADDED"][key]
        for replacement, message in [(("0"*64, marks), "changed source"),
                                     ((pin, marks.replace("13:T:caller", "13:S:setup")), "unpriced")]:
            try:
                cost["ADDED"][key] = replacement
                with self.assertRaisesRegex(ValueError, message):
                    cost["report"](native, entry, body)
            finally:
                cost["ADDED"][key] = pin, marks


if __name__ == "__main__":
    native, entry, body = map(Path, sys.argv[1:])
    lines, info, check = audit["expected"](native, entry, body)
    unittest.main(argv=sys.argv[:1])
