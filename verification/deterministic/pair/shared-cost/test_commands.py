from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import commands as reader


class Prices(unittest.TestCase):
    def setUp(self):
        self.data = reader.observed()

    def test_partition(self):
        result = reader.report(self.data)
        self.assertEqual(result["pairedTrials"], 0)
        for rows in result["arms"].values():
            for k in reader.METRICS:
                self.assertEqual(rows["accepted"][k],
                                 rows["mapOnly"][k] + rows["revalidateOnly"][k] - rows["origin"][k])
                self.assertEqual(rows["allCommands"][k],
                                 rows["accepted"][k] + rows["rejectMap"][k] + rows["rejectReplay"][k])
        self.assertEqual(result["factMinusBinding"]["accepted"],
                         dict(raw=1977449, checking=327674, elaboration=1649775))
        with self.assertRaises(ValueError):
            reader.total(rows, ("origin", "origin"))

    def test_log_ownership(self):
        for module, lines in self.data["logs"].items():
            for i in range(len(lines)):
                with self.subTest(module=module, line=i):
                    copy = deepcopy(self.data)
                    del copy["logs"][module][i]
                    with self.assertRaises(ValueError):
                        reader.report(copy)
        for module in self.data["logs"]:
            copy = deepcopy(self.data)
            copy["logs"][module].append(copy["logs"][module][0])
            with self.assertRaises(ValueError):
                reader.report(copy)
        self.data["logs"]["BindingPrice"][2] = self.data["logs"]["FactPrice"][2]
        with self.assertRaises(ValueError):
            reader.report(self.data)

    def test_intervals(self):
        for arm in reader.ARMS:
            original = self.data["logs"][arm][1]
            for field, value in (("ok", 1), ("setup", False), ("start", -1), ("split", 1),
                                 ("raw", 0), ("checking", 0), ("replay", 4), ("search", 1),
                                 ("name", arm + ".rejectMap"), ("kernelLabels", [])):
                with self.subTest(arm=arm, field=field):
                    row = json.loads(original)
                    row[field] = value
                    self.data["logs"][arm][1] = json.dumps(row)
                    with self.assertRaises(ValueError):
                        reader.report(self.data)
            for bad in ("overlap", "double", "inverted", "misplaced", "duplicate"):
                with self.subTest(arm=arm, issue=bad):
                    row = json.loads(original)
                    expr, kernel, install = row["intervals"]
                    if bad == "overlap":
                        # Translate the entire command. All relative durations
                        # and local interval constraints remain valid.
                        shift = row["start"] - json.loads(self.data["logs"][arm][0])["start"]
                        for interval in [row, expr, kernel, install]:
                            interval["start"] -= shift
                            interval["stop"] -= shift
                    elif bad == "double":
                        row["intervals"].insert(1, kernel)
                    elif bad == "inverted":
                        expr["stop"] = expr["start"]
                    elif bad == "misplaced":
                        install["stop"] = kernel["start"]
                    encoded = json.dumps(row)
                    self.data["logs"][arm][1] = ('{"ok":true,' + encoded[1:] if bad == "duplicate" else encoded)
                    with self.assertRaises(ValueError):
                        reader.report(self.data)
            self.data["logs"][arm][1] = original

    def test_source(self):
        for path in self.data["sources"]:
            copy = deepcopy(self.data)
            copy["sources"][path] = "0" * 64
            with self.assertRaises(ValueError):
                reader.report(copy)


if __name__ == "__main__":
    unittest.main()
