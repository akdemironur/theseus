"""Static checks of proof-source diagnostics. No elaboration or solver."""
from hashlib import sha256
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_tokens as scan

WORDS = """sorry sorryAx admit partial unsafe axiom native_decide implemented_by
           ofReduceBool ofReduceNat""".split()
LIB = Path("tests/framework/partial/Library.lean")


class Surface(unittest.TestCase):
    def test_all_proof_words(self):
        for word in WORDS:
            for body in [word, f"by {word}", f'logInfo m!"{{by {word}}}"', f"-- {word}"]:
                self.assertEqual(scan.forbidden(Path("Theseus/Framework/F.lean"), "\n" + body), (2, word))

    def test_comments_and_diagnostics(self):
        for name, (digest, notes) in scan.REVIEWED.items():
            path = Path(name)
            text = path.read_bytes().decode("utf-8")
            with self.subTest(source=name):
                self.assertEqual(sha256(path.read_bytes()).hexdigest(), digest)
                found = [(text.count("\n", 0, m.start()) + 1, m[0]) for m in scan.FORBIDDEN.finditer(text)]
                sites = [((text.count("\n", 0, m.start()) + 1, m.start() - text.rfind("\n", 0, m.start())),
                          m[0]) for m in scan.FORBIDDEN.finditer(text)]
                self.assertEqual(sites, list(notes.items()))
                for (line, col), word in sites:
                    if word in {"ofReduceNat", "ofReduceBool"}:
                        self.assertTrue(text.splitlines()[line - 1][:col - 1].endswith("`Lean."))
                self.assertIsNone(scan.forbidden(path, text))
                # No permission carries across a source edit, move or new line.
                self.assertEqual(scan.forbidden(path, text + " "), found[0])
                self.assertEqual(scan.forbidden(path, text.replace("\n", "\r\n")), found[0])
                self.assertEqual(scan.forbidden(path.with_suffix(".copy"), text), found[0])
                self.assertIsNotNone(scan.forbidden(path, text.replace(" ", "-", 1)))
                self.assertEqual(scan.forbidden(path, "axiom added : False\n" + text), (1, "axiom"))

    def test_quoted_exclusions_do_not_allow_uses(self):
        path = Path("tests/framework/discovery/DiscoveryAudit.lean")
        text = path.read_bytes().decode("utf-8")
        for target in ("ofReduceBool", "ofReduceNat"):
            old = "`Lean." + target
            self.assertIn(old, text)
            for edit in ("Lean." + target, old + ", Lean." + target):
                self.assertIsNotNone(scan.forbidden(path, text.replace(old, edit, 1)))
        for mod in ("Discover", "DiscoverQuery", "DiscoverPost", "DiscoverObserve",
                    "MutableInfer", "MutableVC", "ScalarInfer"):
            source = Path("Theseus/Framework", mod + ".lean")
            self.assertNotIn(source.as_posix(), scan.REVIEWED)
            self.assertEqual(scan.forbidden(source, "private partial def f := f"), (1, "partial"))

    def test_paths_do_not_consume_neighboring_tokens(self):
        examples = ["import tests.framework.partial.Check",
                    "checkParts env [`tests.framework.partial.Local,`tests.framework.partial.Model]",
                    'atLoc := "tests/framework/partial/list.hpp:3:17"']
        for example in examples:
            self.assertIsNone(scan.forbidden(LIB, example))
            for word in WORDS:
                self.assertEqual(scan.forbidden(LIB, example + " " + word), (1, word))
                self.assertEqual(scan.forbidden(LIB, example + "\n" + word), (2, word))
        self.assertEqual(scan.forbidden(LIB, 'atLoc := "tests/framework/partial/list.hpp:{by sorry}"'),
                         (1, "partial"))
        self.assertEqual(scan.forbidden(LIB, "import tests.framework.partial.F\nprivate partial def f"),
                         (2, "partial"))
        self.assertEqual(scan.forbidden(LIB, "partial def f := `tests.framework.partial.F"), (1, "partial"))
        self.assertEqual(scan.forbidden(Path("tests/LogicClients.lean"), examples[0]), (1, "partial"))

    def test_project_roots(self):
        files = [p for root in ("Theseus/Framework", "Theseus/Applications", "tests/framework")
                 for p in Path(root).rglob("*.lean")]
        self.assertTrue(set(scan.REVIEWED) <= {p.as_posix() for p in files})
        self.assertIn(LIB, files)
        counts = [0, 0, 0]
        for path in files:
            text = path.read_bytes().decode("utf-8")
            self.assertIsNone(scan.forbidden(path, text), str(path))
            counts[0] += sum(1 for _ in scan.FORBIDDEN.finditer(text))
            counts[1] += text.count("tests.framework.partial.")
            counts[2] += text.count("tests/framework/partial/list.hpp")
        self.assertEqual(counts[0], counts[1] + counts[2] + sum(len(notes) for _, notes in scan.REVIEWED.values()))
        print(f"{len(files)} sources, {counts[0]} inspected hits, {counts[1]} module and {counts[2]} header components")


if __name__ == "__main__":
    unittest.main()
