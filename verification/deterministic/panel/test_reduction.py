"""Mutate the focused dependency report in memory. Requires one query output."""
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reduction as r


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = SOURCE.read_bytes()
        cls.g = r.read(cls.raw)

    def test_totals(self):
        data = r.report(self.raw)
        self.assertFalse(data["credit"])
        self.assertEqual(data["totalTokens"], {"spans": [6311, 5371], "whole": [15236, 14253]})
        rows = data["rows"]
        self.assertEqual(sum(len(v["roots"]) for v in rows.values()), 8)
        for scope, table in data["localTokens"].items():
            self.assertEqual(table.keys(), {"IntList", "Queue", "Ring", "Search", "Mini"})
            for name, (a, b) in table.items():
                self.assertGreater(a, b, (scope, name))
        self.assertEqual(len(rows["Queue"]["declarations"]), 2)
        self.assertEqual(len(set(rows["Search"]["roots"].values())), 1)
        self.assertEqual(rows["Ring"]["declarations"][r.APP + "Circular.compareWeighted"], [])

    def test_inventory(self):
        lines = self.raw.splitlines()
        for stale in [lines[1:], lines[:-1], lines + [lines[-1]], lines + [b'["lost","Theseus.X","theorem",1,2,[]]']]:
            with self.assertRaises(ValueError):
                r.read(b"\n".join(stale))
        with self.assertRaisesRegex(ValueError, "unexpected assumptions"):
            r.read(self.raw.replace(b"Quot.sound", b"unknown", 1))

    def test_prices(self):
        for name in ["Nodes.stableTurn", "Circular.ask", "SeekClient.callAt", "Bounded.remove",
                     r.FAILURE, "Rebuild.Scan.refusal", "Rebuild.last_failed"]:
            lines = self.raw.splitlines()
            index, = [i for i, row in enumerate(lines) if row.startswith(f'["{r.APP}{name}",'.encode())]
            row = json.loads(lines[index])
            row[4] -= 1
            lines[index] = json.dumps(row).encode()
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "wrong source range"):
                r.report(b"\n".join(lines))
        with self.assertRaisesRegex(ValueError, "missing declaration"):
            r.read(b"\n".join(line for line in self.raw.splitlines()
                              if not line.startswith(b'["_private.Theseus.Applications.QueueActions.')
                              or b'.pushField","Theseus.Applications.QueueActions"' not in line))
        with self.assertRaisesRegex(ValueError, "missing or ambiguous helper"):
            r.report(self.raw.replace(b".pushField", b".otherField"))

    def test_rollback(self):
        item = r.report(self.raw)["rows"]["Mini"]
        self.assertEqual([set(f["reached"]) for f in item["files"]],
                         [{r.FAILURE, "Rebuild.Scan.refusal"}, {"Rebuild.last_failed"}])
        helper = r.APP + r.FAILURE
        for caller in ["Rebuild.Scan.refusal", "Rebuild.last_failed"]:
            graph = dict(self.g)
            key = r.APP + caller
            deps = list(graph[key][-1])
            deps.remove(helper)
            graph[key] = (*graph[key][:-1], deps)
            with self.subTest(caller=key), self.assertRaisesRegex(ValueError, "lost .*leaveFailure"):
                r.obligations(graph, r.selected())
        graph = dict(self.g)
        deps = list(graph[helper][-1])
        deps.remove("Theseus.Logic.Indexed.Slot.transport")
        graph[helper] = (*graph[helper][:-1], deps)
        with self.assertRaisesRegex(ValueError, "lost Logic.Indexed.Slot.transport"):
            r.obligations(graph, r.selected())

    def test_safety(self):
        for name in ["SeekClient.callAt", "Bounded.pop", "Nodes.reverseSilent", "Circular.originalWindow"]:
            graph = dict(self.g)
            key = r.APP + name
            graph[key] = (*graph[key][:-1], [])
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "lost"):
                r.obligations(graph, r.selected())
        graph = dict(self.g)
        key = r.APP + "Circular.originalWeighted"
        graph[key] = (*graph[key][:-1], [*graph[key][-1], "Theseus.Library.Ring.implementation"])
        with self.assertRaisesRegex(ValueError, "uses Library.Ring.implementation"):
            r.obligations(graph, r.selected())

    def test_disconnected(self):
        lines = self.raw.splitlines()
        for i, line in enumerate(lines):
            if line.startswith(b'["Theseus.Applications.SeekClient.compareCursor",'):
                row = json.loads(line)
                row[-1] = []
                lines[i] = json.dumps(row).encode()
                break
        with self.assertRaisesRegex(ValueError, "disconnected|unrelated"):
            r.read(b"\n".join(lines))


if __name__ == "__main__":
    SOURCE = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
