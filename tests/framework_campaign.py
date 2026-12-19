"""Negative controls for the combined denominator. No generator is launched."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fuzz"))
import framework_campaign as suite

GROUPS = {"scalar": ("reference", "branch", "framed", "loop"),
          "guard": ("guard",), "reverse": ("reverse",), "search": ("search",), "fifo": ("fifo",),
          "selected": ("unique", "list", "history", "mini", "refarray", "dynamic", "queue", "ring")}


class Denominator(unittest.TestCase):
    def setUp(self):
        self.manifest = suite.manifest()
        self.parts = {}
        for group, families in GROUPS.items():
            records = [dict(family=f, point=k, origin=o, audited=1, source_sha256=src,
                            spec_sha256=spec, structure_sha256=shape)
                       for f, k, o, src, spec, shape in self.manifest if f in families]
            n = len(records)
            sizes = Counter(row["family"] for row in records)
            self.parts[group] = dict(planned=n, passed=n, records=records, complete_frozen=True,
                                     native=4*n, complete_searches=n-sizes["fifo"],
                                     automatic_clients=n-sum(sizes[f] for f in ("mini","dynamic","refarray")),
                                     automatic_bodies=n if group == "scalar" else 0,
                                     annotated_bodies=sizes["loop"], callback_bodies=sizes["loop"],
                                     assisted_cuts=sizes["guard"], assisted_bodies=sizes["guard"]+sizes["reverse"])

    def test_coverage(self):
        report = suite.combine(self.parts, self.manifest, True)
        self.assertEqual((report["planned"], report["sources"], report["shapes"]), (309, 308, 138))
        self.assertEqual(report["totals"]["automatic_clients"], 249)

    def test_bad_row(self):
        for name, value in (("origin", "replay"), ("point", "edge-19"), ("audited", 0),
                            ("spec_sha256", "other"), ("source_sha256", "other"),
                            ("structure_sha256", "other")):
            altered = deepcopy(self.parts)
            altered["guard"]["records"][0][name] = value
            with self.assertRaises(ValueError, msg=name):
                suite.combine(altered, self.manifest, True)
        rows = self.parts["reverse"]["records"]
        rows[0] = rows[1]
        with self.assertRaises(ValueError):
            suite.combine(self.parts, self.manifest, True)

    def test_bad_counts(self):
        for group, name in (("guard","assisted_cuts"), ("reverse","assisted_bodies"),
                            ("selected","complete_frozen"), ("fifo","passed")):
            altered = deepcopy(self.parts)
            altered[group][name] = 0
            with self.assertRaises(ValueError, msg=name):
                suite.combine(altered, self.manifest, True)
        for name in ("planned", "passed", "automatic_clients", "complete_searches", "native",
                     "automatic_bodies", "callback_bodies", "annotated_bodies"):
            altered = deepcopy(self.parts)
            altered["scalar"][name] -= 1
            with self.assertRaises(ValueError, msg=name):
                suite.combine(altered, self.manifest, True)
        del self.parts["guard"]
        with self.assertRaises(ValueError):
            suite.combine(self.parts, self.manifest, True)


if __name__ == "__main__":
    unittest.main()
