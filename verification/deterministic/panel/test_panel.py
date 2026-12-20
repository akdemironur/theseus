"""Fast mutation controls for the matched panel. Optionally use actual meter records."""
from argparse import ArgumentParser
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import panel
import records

SNAPSHOT = panel.read(panel.MANIFEST)
options = None


class Plan(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual(SNAPSHOT["schedule"], panel.schedule())
        self.assertEqual(len({p["id"] for p in panel.schedule()}), 10)
        for i, trial in enumerate(panel.schedule()):
            roles = ["B0a", "B0b"] if i < 5 else ["B0", "B1"]
            self.assertEqual(trial["order"], roles[::-1] if (i % 5) % 2 else roles)

    def test_fixed_plan(self):
        self.assertEqual(len({tuple(r[:2]) for r in SNAPSHOT["cases"]}), 27)
        self.assertEqual(len({r[0] for r in SNAPSHOT["cases"]}), 21)
        self.assertEqual(SNAPSHOT["generated"]["rows"], 309)
        search = [r for r in SNAPSHOT["cases"] if r[0].startswith("search.client")]
        self.assertEqual(len({r[1] for r in search}), 1)
        self.assertEqual(len({r[6] for r in search}), 2)
        self.assertEqual(SNAPSHOT["tokens"]["spans"]["family"]["body"]["Search"][0], 23422)
        self.assertEqual(len(SNAPSHOT["selection"]["tasks"]), 16)

    def test_matching_scope(self):
        plan = panel.read(HERE.parents[1] / "measurement-framework.json")
        self.assertEqual(panel.key([panel.fixed(c) for c in plan["cases"]]), SNAPSHOT["common_scope"])
        panel.match(plan, plan)
        for field in ("program", "imports", "launch_link", "eligible", "shape"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "task scope"):
                changed = deepcopy(plan)
                changed["cases"][0][field] = "different"
                panel.match(plan, changed)
        for field in ("link_exclude", "link_barrier", "exclude", "barrier"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "lost " + field):
                changed = deepcopy(plan)
                row = changed["cases"][0]
                if not field.startswith("link"):
                    row = row["attempts"][0]
                row[field].clear()
                panel.match(plan, changed)
        changed = deepcopy(plan)
        changed["cases"][-1] = changed["cases"][0]
        with self.assertRaisesRegex(ValueError, "order and coverage"):
            panel.match(plan, changed)

    def test_relocated_cost_files(self):
        with TemporaryDirectory() as tmp:
            a, b = Path(tmp) / "first", Path(tmp) / "other path"
            module = ["A", ["B", "C"]]
            term = ["x", "A", "theorem", 2, 3, ["u", "v"]]
            for i, folder in enumerate((a, b)):
                folder.mkdir()
                for name in SNAPSHOT["charges"]:
                    if name.endswith(".json"):
                        (folder / name).write_text(json.dumps(dict(z=1, a=2),
                                                              sort_keys=bool(i), indent=i))
                (folder / "Query.lean").write_text("import A\n")
                rows = [module, term] if i == 0 else [term, module]
                (folder / "terms.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
            self.assertEqual(panel.cost_pins(a), panel.cost_pins(b))
            graph = b / "terms.jsonl"
            graph.write_text(graph.read_text().replace('"u", "v"', '"v", "u"'))
            self.assertNotEqual(panel.cost_pins(a), panel.cost_pins(b))
            graph.write_text(graph.read_text() + json.dumps(term) + "\n")
            with self.assertRaisesRegex(ValueError, "duplicate graph"):
                panel.cost_pins(b)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if options and options.run:
            cls.reference = records.assemble(options.b0, options.run)
        else:
            row = dict(target="A.f", definition="def-f", dependencies="ctx", audit="ok",
                       imports=["app.cpp"], sources_linked={"app.cpp": "version-1"},
                       **{"class": "interactive"})
            arm = dict(inputs="inputs", machine="machine", records=[row, dict(row, target="A.g")])
            cls.reference = dict(replay=dict(modules=["A", "B"]), generators={"g": "v1"},
                                 arms=dict(framework=arm))

    def test_round_trip(self):
        records.validate(self.reference, json.loads(json.dumps(self.reference)))

    def test_missing_or_duplicate(self):
        for missing in (True, False):
            changed = deepcopy(self.reference)
            rows = changed["arms"]["framework"]["records"]
            if missing:
                rows.pop()
            else:
                rows.append(rows[0])
            with self.assertRaisesRegex(ValueError, "missing or extra"):
                records.validate(self.reference, changed)
        changed = deepcopy(self.reference)
        rows = changed["arms"]["framework"]["records"]
        rows[1] = rows[0]
        with self.assertRaisesRegex(ValueError, "trial 1"):
            records.validate(self.reference, changed)

    def test_changed_on_one_row(self):
        for field, value in (("target", "A.h"), ("definition", "changed-same-type"),
                             ("dependencies", "other"), ("audit", "failed"),
                             ("imports", ["stale"]), ("sources_linked", {"app.cpp": "edited"}),
                             ("class", "legacy")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"trial 0 {field}"):
                changed = deepcopy(self.reference)
                changed["arms"]["framework"]["records"][0][field] = value
                records.validate(self.reference, changed)

    def test_replay_and_generator(self):
        for field in ("replay", "generators"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "changed " + field):
                changed = deepcopy(self.reference)
                changed[field].pop(next(iter(changed[field])))
                records.validate(self.reference, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--b0", type=panel.canonical)
    parser.add_argument("--run", type=panel.canonical)
    options = parser.parse_args()
    panel.require(bool(options.b0) == bool(options.run), "supply both --b0 and --run")
    unittest.main(argv=[sys.argv[0]])
