"""Deterministic generation and isolation checks, no external jobs."""
from copy import deepcopy
import os
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import linear_reference as linear
import check_linear_reference as reader
from proof_campaign import Case


class Reference(unittest.TestCase):
    def test_domain(self):
        for c in [Case("framed", 0, 4, 4), Case("reference", -1, 4, 4),
                  Case("reference", 0, 21, 4), Case("reference", 0, 4, 0)]:
            with self.assertRaises(ValueError):
                linear.body(c)

    def test_first_operation(self):
        sites = set()
        for shape in range(4):
            for k in range(1, 8):
                texts = set()
                for n in range(2, 21):
                    c = Case("reference", shape, n, k)
                    line = c.render("source").splitlines()[1].strip()
                    if m := re.fullmatch(r"x = x \+ (\d+);", line):
                        d = int(m[1])
                    else:
                        self.assertIn(line, ["++x;", "return x++;"])
                        d = 1
                    self.assertTrue(1 <= d <= k)
                    text = linear.body(c)
                    self.assertIn(f"guard_target = Fits (x + {d})", text)
                    self.assertEqual(text.count(linear.LEMMA + ".fits"), 1)
                    self.assertNotIn("cpp_verify", text)
                    self.assertEqual(c.spec()["allowed"], [2 * (n + k) - 1])
                    old = linear.scalar.scalar(c)["Body"]
                    def statement(source):
                        return source.split("theorem implementation ")[1].split(" := by")[0]
                    self.assertEqual(statement(text), statement(old).replace("_domain", "domain"))
                    texts.add(text)
                    sites.add((shape, n, k))
                self.assertEqual(len(texts), 1)
        self.assertEqual(len(sites), 532)

    def test_scope(self):
        path = Path("/trial")
        for name, deps in linear.ORDER.items():
            roots = linear.search(path, deps, path / "support", "/lib", body_proof=name == "Body")
            visible = roots.split(os.pathsep)
            self.assertEqual(len(visible), len(set(visible)))
            self.assertEqual("/trial/support" in visible, name in {"Body", "Audit", "Link"})
            if name in {"Caller", "Facts", "Witness", "Body"}:
                self.assertEqual([d for d in visible if d not in ("/lib", "/trial/support")],
                                 ["/trial/Program"])
        self.assertNotIn("Witness", linear.ORDER["Link"])
        self.assertNotIn("Audit", linear.ORDER["Witness"])

    def test_audit_retained(self):
        c = Case("reference", 1, 2, 1)
        actual = linear.plan(c)
        self.assertEqual(actual["Caller"], linear.scalar.scalar(c)["Caller"])
        self.assertEqual(actual["Link"], linear.scalar.link(c))
        old = linear.scalar.audit(c, c.render("controls"))
        start, end = old.split("\nnamespace Campaign\n")
        self.assertTrue(actual["Audit"].startswith(start))
        self.assertTrue(actual["Audit"].endswith(end))
        self.assertIn('audit "first expression" [body] excluded linear', actual["Audit"])
        self.assertIn('audit "linked certificates" [``Campaign.verified] excluded linear', actual["Audit"])
        with patch.object(Case, "render", return_value={}):
            with self.assertRaisesRegex(ValueError, "missing scalar controls"):
                linear.audit(c)
        with patch.object(linear.scalar, "audit", return_value=old + "\nnamespace Campaign\n"):
            with self.assertRaisesRegex(ValueError, "changed scalar audit scope"):
                linear.audit(c)


def controls(work):
    results = reader.review(work)
    plan = reader.read(work / "plan.json")
    point, case = plan["cases"][0]
    path = work / "0"
    row = reader.read(path / "result.json")
    for *keys, changed in [
        ("case", "n", 0), ("native", []), ("search", "partial"), ("controls", []),
        ("commands", "replay", "status", 1), ("commands", "replay", "stdout", ""),
        ("commands", "replay", "cmd", []), ("commands", "Body", "cmd", []),
        ("commands", "Audit", "stdout", ""), ("proposed", "Body", row["modules"]["Caller"]),
        ("paths", "Caller", row["paths"]["Link"]), ("paths", "Body", row["paths"]["Audit"]),
        ("status", "unresolved"), ("body_class", "automatic"),
    ]:
        copy = deepcopy(row)
        cursor = copy
        for key in keys[:-1]:
            cursor = cursor[key]
        cursor[keys[-1]] = changed
        try:
            reader.check_case(path, work / "support", plan["installed"], point, case, copy)
        except ValueError:
            continue
        raise AssertionError(keys)
    print("receipt mutations rejected", results)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--record":
        controls(Path(sys.argv[2]).resolve())
    else:
        unittest.main(verbosity=2)
