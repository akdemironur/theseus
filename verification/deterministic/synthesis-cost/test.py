"""Check the static reader and deliberately change one condition at a time."""
from pathlib import Path
import runpy
import unittest

reader = runpy.run_path(str(Path(__file__).with_name("count.py")))
pins, meter, source = reader["load"]()
result = reader["prices"](source, meter)


class CostTest(unittest.TestCase):
    def test_matched_heads(self):
        # Bypass the pins in memory. Each change must be caught at its own cut.
        for mod, row, old, new, reason in [
            ("InvariantList", 56, "65535", "65536", "traversal"),
            ("PropagationSeries", 63, "(answer n)", "(answer 0)", "traversal"),
            ("TemplateChecksum", 82, "out all.length", "out 0", "traversal"),
            ("InvariantSeries", 125, "size + 3", "size + 2", "invocation"),
            ("InvariantList", 155, "s all)", "s [])", "invocation"),
            ("TemplateSeries", 139, "∗ R", "∗ emp", "goal"),
            ("TemplateChecksum", 184, "s all", "s []", "goal"),
            ("TemplateSeries", 159, "inferred _ mode", "direct _", "selection"),
            ("Propagation", 150, "constrained", "extra", "method constructors"),
            ("AuxiliaryControls", 21, "xs.reverse", "xs", "ticket equality"),
            ("AuxiliaryChecksum", 17, "replay 3", "replay 5", "split adapter"),
            ("AuxiliaryChecksum", 104, "InvariantList", "RecurrenceChecksum", "split adapter"),
        ]:
            with self.subTest(mod=mod, row=row):
                lines = source[mod].copy()
                self.assertIn(old, lines[row-1])
                lines[row-1] = lines[row-1].replace(old, new)
                changed = {**source, mod: lines}
                with self.assertRaisesRegex(ValueError, "^" + reason):
                    reader["signatures"](changed, reader["partition"](changed))

    def test_coverage(self):
        for delta, reason in [(1, "unpriced tail"), (-1, "bad interval")]:
            lines = source["TemplateFacts"]
            changed = {**source, "TemplateFacts": lines + ["extra"] if delta > 0 else lines[:-1]}
            with self.assertRaisesRegex(ValueError, reason):
                reader["partition"](changed)
        self.assertIsNone(result["kernelTermNodes"])
        for row in result["cuts"].values():
            self.assertIsNone(row["physicalOnly"])
            self.assertIsNone(row["propagation"]["invocation"])

    def test_union_against_meter(self):
        # Independently price two full invocations from explicit line ranges.
        # Use one allowed category to request lexical totals only.
        def cost(mod, a, b):
            return dict(path=reader["PATHS"][mod], lines=[a, b], category="lemma")

        common = [cost("RecurrenceCases", 1, 48), cost("RecurrenceActivation", 1, 229)]
        series = [cost("RecurrenceCases", a, b) for a, b in [(49,55), (63,79), (104,110)]]
        series += [cost("RecurrenceSeries", 1, 128), cost("RecurrenceSeriesCall", 1, 91)]
        chain = [cost("RecurrenceCases", 56, 62), cost("RecurrenceCases", 80, 103),
                 cost("RecurrenceChecksum", 1, 112), cost("RecurrenceFrame", 1, 101),
                 cost("RecurrencePhysical", 1, 101), cost("RecurrenceLoop", 1, 106),
                 cost("RecurrenceCall", 1, 119)]
        tasks = [dict(id=name, corpus="comparison", family="both", capability="test",
                      kind="body", cost=common+spans) for name, spans in [("series", series), ("checksum", chain)]]
        expected = meter["effort"](dict(tasks=tasks, files=pins, baseline="plan", shared=[]), reader["ROOT"])
        for name in ("series", "checksum"):
            self.assertEqual(expected["tasks"][name]["authored"], result["cuts"][name]["plan"]["invocation"])
        self.assertEqual(expected["combined"]["authored"], result["unions"]["plan.invocation"])

    def test_arms_share_proof(self):
        u, b = result["unions"], result["blocks"]
        for unit in ("lines", "tokens"):
            diff = b["TemplateFacts.inferred"][unit] - b["TemplateFacts.direct"][unit]
            diff += b["PropagationCases.check"][unit]
            self.assertEqual(u["automatic.traversal"][unit] - u["fixed.traversal"][unit], diff)
            for mod in ["TemplateSeries", "TemplateChecksum"]:
                diff += b[mod+".inferred"][unit] - b[mod+".direct"][unit]
                self.assertTrue({"PropagationProof", "Recurrence", "InvariantReplay"} <=
                                set(result["closures"][mod]["modules"]))
            self.assertEqual(u["automatic.invocation"][unit] - u["fixed.invocation"][unit], diff)


if __name__ == "__main__":
    unittest.main(verbosity=2)
