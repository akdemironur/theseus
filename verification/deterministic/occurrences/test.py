"""Negative reader tests on copies of one actual pair. No process execution."""
from pathlib import Path
import os
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import compare, controls, measurements, parse
from verify import FIT, PROVIDER, SPEC, read, resolution, validate


class Mutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = Path(sys.argv[1])
        cls.objects = folder / "objects"
        cls.bases = list(map(Path, read(folder / "identity.json")["env"]["LEAN_PATH"].split(os.pathsep)))
        cls.body, cls.facts = map(parse, (folder / "isolated.log").read_text().splitlines())
        cls.control = parse((folder / "controls.log").read_text())
        for row in (cls.body, cls.facts):
            validate(row)
        controls(cls.control)

    def test_duplicated_fields(self):
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            parse('{"checked":false,"checked":true}')

    def test_same_import_names_different_visibility(self):
        a, b, *others = self.body["imports"]
        with self.assertRaisesRegex(ValueError, "direct imports"):
            validate(dict(self.body, imports=[b, a, *others]))

    def test_part_order(self):
        base, *others = self.body["parts"]
        with self.assertRaisesRegex(ValueError, "ordered resolved"):
            resolution([dict(base, files=base["files"][::-1]), *others], self.bases)

    def test_extension_state(self):
        base, *others = self.body["parts"]
        with self.assertRaisesRegex(ValueError, "parts"):
            compare(self.body, dict(self.body, parts=[dict(base, entries=0), *others]))

    def test_duplicate_occurrence(self):
        # Dropping this name leaves the global set of theorem names unchanged.
        self.assertEqual(self.body["roots"][0]["name"], FIT)
        self.assertEqual(self.facts["roots"][0]["name"], FIT)
        with self.assertRaisesRegex(ValueError, "physical declaration order"):
            validate(dict(self.facts, roots=self.facts["roots"][1:]))
        filtered = [o for o in self.body["origins"] if o[-1] != "import-duplicate"]
        with self.assertRaisesRegex(ValueError, "origins"):
            compare(self.body, dict(self.body, origins=filtered))

    def test_skipped_claimed_checked(self):
        first, *rest = self.body["roots"]
        with self.assertRaisesRegex(ValueError, "occurrence"):
            validate(dict(self.body, roots=[dict(first, disposition="skip-duplicate"), *rest]))
        with self.assertRaisesRegex(ValueError, "mutation"):
            controls(dict(self.control, skipped=[]))

    def test_stale_policy(self):
        *others, proof = self.body["roots"]
        with self.assertRaisesRegex(ValueError, "live policy"):
            validate(dict(self.body, roots=[*others, dict(proof, forbidden=proof["forbidden"][1:])]))

    def test_sibling_edge(self):
        nodes = [[n, m, k, (es + [SPEC] if n == PROVIDER else es)] for n, m, k, es in self.body["nodes"]]
        with self.assertRaisesRegex(ValueError, "incomplete graph"):
            validate(dict(self.body, nodes=nodes))

    def test_axioms(self):
        *others, proof = self.body["roots"]
        with self.assertRaisesRegex(ValueError, "assumptions"):
            validate(dict(self.body, roots=[*others, dict(proof, axioms=[])]))

    def test_reuse_boundary(self):
        rows = [dict(self.body, cacheHits=1), self.facts]
        with self.assertRaisesRegex(ValueError, "reuse boundary"):
            measurements(rows, "isolated", self.objects, None)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("pass the shadow evidence directory")
    unittest.main(argv=sys.argv[:1], verbosity=2)
