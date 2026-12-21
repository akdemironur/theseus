"""Offline checks for the read-only renderer and mathematical oracle."""
from itertools import product
from pathlib import Path
import re
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from readonly_cases import BOUNDARIES, Input
import readonly_property as driver


class ReadonlyCases(unittest.TestCase):
    def test_domain(self):
        for i, limit in enumerate((8, 256, 125)):
            for bad in (-1, limit, False, 1.0, "0", None):
                args = [0, 0, 0]
                args[i] = bad
                with self.assertRaises(ValueError):
                    Input(*args)

    def test_boundaries(self):
        self.assertEqual(BOUNDARIES, ((0, 0, 0), (1, 255, 24), (2, 0, 20), (3, 228, 17),
                                     (4, 0, 20), (5, 255, 23), (6, 213, 21), (7, 228, 20)))
        cases = [Input(*args) for args in BOUNDARIES]
        self.assertEqual([c.oracle() for c in cases], [0, 4, 4, 2, 0, 4, 0, 1])
        self.assertEqual(len({c.source().split("int main")[0] for c in cases}), 8)

    def test_every_draw(self):
        # Enumerate base-four digits, avoiding the reader's bit shifts and histogram.
        for digits in product(range(4), repeat=4):
            packed = sum(x * p for x, p in zip(digits, (1, 4, 16, 64)))
            for s in range(8):
                a = sorted(digits) if s >= 4 else list(digits)
                for n, k in product(range(5), repeat=2):
                    if s in (0, 2):
                        want = sum(x == k for x in a[:n])
                    elif s in (1, 3):
                        want = sum(x < k for x in a[:n])
                    elif s in (4, 6):
                        want = next((i for i in range(n) if a[i] >= k), n)
                    else:
                        want = next((i for i in range(n) if a[i] > k), n)
                    for tag in range(5):
                        c = Input(s, packed, tag * 25 + n * 5 + k)
                        self.assertEqual((c.array, c.length, c.key, c.name, c.oracle()),
                                         (a, n, k, f"view_{tag}", want), c)

    def test_templates(self):
        tests = ("items[cursor] == pivot", "items[cursor] < pivot", "pivot == items[cursor]",
                 "pivot > items[cursor]", "items[at] < pivot", "items[at] <= pivot",
                 "pivot <= items[at]", "pivot < items[at]")
        results = ("xs.count k", "xs.countP (fun x => decide (x < k))",
                   "xs.findIdx (fun x => decide (k ≤ x))", "xs.findIdx (fun x => decide (k < x))")
        for s, order in enumerate(("ank", "kan", "nka", "nak", "kna", "akn", "nka", "kan")):
            c = Input(s, 27, 97)
            def join(a, n, k, order=order):
                return ", ".join(dict(a=a, n=n, k=k)[x] for x in order)
            src, body, contract, caller = c.source(), c.body(), c.contract(), c.caller()
            symbol = "_Z6view_3" + ("PKiii", "iPKii", "iiPKi")[order.index("a")]
            self.assertEqual(src.splitlines()[0], "int view_3(" + join("const int* items", "int n", "int pivot") + ") {")
            self.assertIn("return view_3(" + join("cells", "4", "2") + ");", src)
            self.assertIn("int cells[4]{" + ("0, 1, 2, 3" if s >= 4 else "3, 2, 1, 0") + "};", src)
            self.assertIn(f"if ({tests[s]})", src)
            self.assertIn("while (" + ("cursor < n", "n > cursor", "begin < end", "end > begin")[s//2] + ")", src)
            if s >= 4:
                updates = re.findall(r"(?:begin = at \+ 1|end = at);", src)
                low, high = "begin = at + 1;", "end = at;"
                self.assertEqual(updates, [low, high] if s < 6 else [high, low])
            else:
                self.assertEqual(re.findall(r"\+\+\w+;", src), ["++total;", "++cursor;"])
            domain = "xs.length ≤ 2147483647" + (" ∧ xs.Pairwise (· ≤ ·)" if s >= 4 else "")
            j = (2 if s >= 4 else 0) + s % 2
            self.assertIn(f'cpp_readonly program "{symbol}"\n  requires (fun xs _ => {domain})\n'
                          f'  ensures (fun xs k => {results[j]})', body)
            self.assertEqual(c.body(True), body.replace(results[j], results[j ^ 1]))
            self.assertIn(f'Contract program "{symbol}"', contract)
            self.assertIn("a n k => [" + join(".ptr a", ".int n", ".int k") + "]", contract)
            self.assertIn(f"(fun xs _ => {domain}) (fun _ => {6 if s >= 4 else 5}) result", contract)
            self.assertIn(f": Int := {results[j]}", contract)
            self.assertEqual(re.findall(r"Eval\.(cast|lit)", caller), ["cast" if x == "a" else "lit" for x in order])
            self.assertIn("returnQuery provider 4 2", caller)
            self.assertIn("returnQuery provider 4 3", c.caller(True))
            self.assertEqual(caller.splitlines()[:2], ["import Contract", "import ScalarReturn"])
            self.assertEqual(body.splitlines()[:2], ["import Theseus.Framework.ScalarInfer", "import Program"])
            self.assertIn("theorem implementation : Public := correct", c.link())
            self.assertIn(f"example : VerifiedMain program (· = {c.oracle()})", c.audit())

    def test_refusal_identity(self):
        reason = "prefix update disagrees with the path"
        first = f"BadBody.lean:8:0: error: {reason}\ncase isFalse\n"
        second = first.replace("isFalse", "isTrue")
        driver.check_refusal("BadBody", reason, first + second)
        for text in (first, second + first, first * 2, first + second + "error: unrelated",
                     first + second.replace("BadBody", "Other"), second.replace(reason, "timeout")):
            with self.assertRaisesRegex(ValueError, "wrong refusal"):
                driver.check_refusal("BadBody", reason, text)

    def test_model_bounds(self):
        def observe(status, stdout, stderr="", retry="complete\nok 2\n"):
            record = dict(commands={}, selection=dict(allowed=[2]))

            def stage(folder, report, name, *args, **kwargs):
                if name == "fixed":
                    return "ok 2\n"
                if name == "all":
                    report["commands"][name] = dict(status=status, stdout=stdout, stderr=stderr)
                    if status:
                        raise ValueError("search incomplete")
                    return stdout
                if name == "coalesced":
                    self.assertIn("--coalesce", args)
                    return retry
                self.assertEqual(name, "native")
                return "2\n" * 4

            with patch.object(driver, "run", stage):
                driver.observe(Path("."), record, {"THESEUS": "theseus"})
            return record["coalesced"]

        self.assertFalse(observe(0, "complete\nok 2\n"))
        self.assertTrue(observe(6, "incomplete nodes\nok 2\n"))
        for invalid in [(6, "incomplete nodes\nok 3\n"), (6, "incomplete fuel\n"),
                        (6, "incomplete nodes\n", "error"), (0, "complete\nok 2\nok 3\n"),
                        (6, "incomplete nodes\n", "", "incomplete nodes\n")]:
            with self.assertRaises(ValueError):
                observe(*invalid)

    def test_shape_preserving_reduction(self):
        # Exercise the real selector with synthetic streams. Modes include
        # a nonzero count shrinking from four to one, and a zero count.
        def choose(key, children):
            draws = [(i % 8, i, i % 5 * 5) for i in range(31)] + [(0, 255, key)]
            streams = {"draw": draws, "shrink-1": children,
                       "shrink-2": [(0, 255, key), (0, 85, key)]}

            def fake(out, record, stage, *args, **kwargs):
                rows = "".join(f"{s} {p} {q}\n" for s, p, q in streams[stage])
                record["commands"][stage] = {"stdout": rows}

            record = {"commands": {}}
            with patch.object(driver, "run", fake):
                case = driver.choose(SimpleNamespace(out=Path("."), index=31), record, {})
            self.assertEqual(case, Input(0, 255, key))
            return [Input(**r) for r in record["syntheticShrink"]]

        for key, best, other in [(23, 3, 20), (20, 85, 23)]:
            # Lowest packed values change the selector or zero class.
            candidates = [(0, 0, other), (0, 0, key), (0, 255, key), (0, best, key)]
            self.assertEqual(choose(key, candidates), [Input(0, 255, key), Input(0, best, key)])
            with self.assertRaisesRegex(ValueError, "no preserving synthetic shrink"):
                choose(key, candidates[:-1])
        with self.assertRaisesRegex(ValueError, "shrinker changed shape"):
            choose(23, [(1, 3, 23)])


if __name__ == "__main__":
    unittest.main()
