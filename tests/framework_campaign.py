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
            for i, row in enumerate(records):
                family = row["family"]
                row.update(elapsed=0.25 + i, controls=0 if group == "selected" else [])
                if group == "guard":
                    row.update(body_class="assisted", cut_class="assisted", first=dict(caller=True, client=True))
                elif group == "scalar":
                    row.update(body_class="annotated" if family == "loop" else "specification-only",
                               first=dict(caller=True, implementation=True))
                    if family == "loop":
                        row["first"]["increment"] = True
                else:
                    row.update(automatic_client=family not in ("mini", "dynamic", "refarray"))
                if group == "fifo":
                    row.update(schedules=1+int(i < 13), complete_search=i < 4)
            n = len(records)
            sizes = Counter(row["family"] for row in records)
            self.parts[group] = dict(planned=n, passed=n, records=records, complete_frozen=True,
                                     native=4*n, complete_searches=4 if group == "fifo" else n,
                                     audited=n, controls=0, schedules=34 if group == "fifo" else 0,
                                     automatic_clients=n-sum(sizes[f] for f in ("mini","dynamic","refarray")),
                                     automatic_bodies=n if group == "scalar" else 0,
                                     annotated_bodies=sizes["loop"], callback_bodies=sizes["loop"],
                                     assisted_cuts=sizes["guard"], assisted_bodies=sizes["guard"]+sizes["reverse"])

    def test_coverage(self):
        report = suite.combine(self.parts, self.manifest, True)
        self.assertEqual((report["planned"], report["sources"], report["shapes"]), (309, 308, 138))
        self.assertEqual(report["totals"]["automatic_clients"], 249)

    def test_unchanged_totals(self):
        rows = self.parts["selected"]["records"]
        yes = next(r for r in rows if r["family"] == "queue")
        no = next(r for r in rows if r["family"] == "dynamic")
        yes["automatic_client"], no["automatic_client"] = False, True
        with self.assertRaisesRegex(ValueError, "invocation class"):
            suite.combine(self.parts, self.manifest, True)

    def test_bad_evidence(self):
        for group, key, value in (("guard", "cut_class", "automatic"),
                                  ("scalar", "first", {"caller": True}),
                                  ("fifo", "schedules", 0), ("fifo", "complete_search", 1),
                                  ("reverse", "elapsed", float("nan")),
                                  ("search", "complete_search", False),
                                  ("selected", "controls", -1)):
            parts = deepcopy(self.parts)
            parts[group]["records"][0][key] = value
            with self.assertRaises(ValueError, msg=key):
                suite.combine(parts, self.manifest, True)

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
