"""Negative controls for the combined denominator. No generator is launched."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fuzz"))
import framework_campaign as suite
import selected_report as selected
from proof_campaign import Case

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


class SelectedControls(unittest.TestCase):
    def test_array_probes(self):
        for family, names in (("dynamic", ["wrong_result", "wrong_extent"]),
                              ("refarray", ["wrong_result", "wrong_capacity", "foreign_dictionary"])):
            c = Case(family, 0, 1, 1)
            self.assertEqual(selected.control_count(None, c, dict(controls=names), False), len(names))
            for altered in (names[:-1], names + names[:1], names[::-1], ["dummy", *names[1:]]):
                with self.assertRaisesRegex(ValueError, "array negative probes"):
                    selected.control_count(None, c, dict(controls=altered), False)

    def test_invented_probes(self):
        for family in ("unique", "list", "ring", "queue"):
            c = Case(family, 0, 1, 1)
            count = selected.control_count(None, c, {}, True)
            self.assertEqual(count, int(family in ("queue", "ring")))
            with self.assertRaisesRegex(ValueError, "unexpected negative probes"):
                selected.control_count(None, c, dict(controls=["dummy"]), True)

    def test_paired_probe(self):
        c = Case("mini", 0, 1, 1)
        commands = dict.fromkeys(["Program", "Caller", "Audit", "Link", "Witness"])
        saved = dict(controls=[], commands=commands)
        self.assertEqual(selected.control_count(None, c, saved, False), 0)
        saved["controls"] = ["stale_source", "edited_id", "stale_header", "Wrong"]
        output = ("Wrong.lean:11:56: error: Tactic `rfl` failed: The left-hand side\n"
                  "case answer\n⊢ (Framework.checked (inspect program) ⋯).args.answer = 5\n")
        commands["Wrong"] = dict(status=1, wall_s=1, stderr="", stdout=output,
                                 cmd=["lean", "-j1", "-R", ".", "-o", "Wrong.olean", "Wrong.lean"])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Wrong.lean"
            path.write_text(selected.history.recovering(5))
            self.assertEqual(selected.control_count(path.parent, c, saved, True), 4)
            for change in (dict(stdout="Wrong.lean:11:56: error: unknown constant\n"),
                           dict(stdout=output.replace("= 5", "= 7")), dict(stdout=output + "⊢ True\n"),
                           dict(cmd=["other"]), dict(status=True), dict(wall_s=241)):
                altered = deepcopy(saved)
                altered["commands"]["Wrong"].update(change)
                with self.assertRaises(ValueError):
                    selected.control_count(path.parent, c, altered, True)
            path.write_text(selected.history.recovering(6))
            with self.assertRaisesRegex(ValueError, "changed claim"):
                selected.control_count(path.parent, c, saved, True)

    def test_history_rejection_site(self):
        c = Case("history", 0, 1, 1)
        commands = dict.fromkeys(["Program", "Caller", "Audit", "Link", "Witness"])
        goal = "⊢ VerifiedMain program (fun x => x = 13) fun x => False"
        tests = {
            "Wrong": (selected.history.caller(14), "case answer.«case.cpp:14:10»",
                      "⊢ Framework.Companion.Interface.answer "
                      "(Framework.checked (Framework.Companion.read Caller.Spec program) ⋯) = 14"),
            "Missing": (selected.history.caller(13, 0), "case «case.cpp:14:10 missing compatible companion»", goal),
            "Ambiguous": (selected.history.caller(13, 2), "case «case.cpp:14:10 ambiguous contracts»", goal),
        }
        saved = dict(controls=["stale_source", "edited_id", "stale_header", *tests], commands=commands)
        with TemporaryDirectory() as tmp:
            for name, (source, tag, residual) in tests.items():
                (Path(tmp) / f"{name}.lean").write_text(source)
                commands[name] = dict(cmd=["lean", "-j1", "-R", ".", "-o", f"{name}.olean", f"{name}.lean"],
                                      status=1, wall_s=1, stderr="",
                                      stdout=f"{name}.lean:11:54: error: unsolved goals\n{tag}\n{residual}\n")
            self.assertEqual(selected.control_count(Path(tmp), c, saved, True), 6)
            original = commands["Missing"]["stdout"]
            for changed in (original.replace("14:10", "10:14"),
                            original.replace("missing compatible companion", "ambiguous contracts")):
                commands["Missing"]["stdout"] = changed
                with self.assertRaisesRegex(ValueError, "failure reason"):
                    selected.control_count(Path(tmp), c, saved, True)


if __name__ == "__main__":
    unittest.main()
