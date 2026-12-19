"""Reader-only controls. Optional --evidence checks archived serial comparison records."""
from argparse import ArgumentParser
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_overlay as O


class Controls(unittest.TestCase):
    def test_stage(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            rss = folder / "proof.rss"
            profile = folder / "proof.json"
            rss.write_text("1862\n")
            # Profile a child beneath a selected scope and an unrelated sibling.
            profile.write_text(json.dumps(dict(threads=[dict(
                stackTable=dict(frame=[0, 1, 2], prefix=[None, 0, None]),
                frameTable=dict(func=[0, 1, 2]), funcTable=dict(name=[0, 1, 2]),
                stringArray=["Elab.async", "child", "other"],
                samples=dict(stack=[0, 1, 2], weight=[2000000, 3000000, 10000000]))])))
            record = dict(stage="proof", peak_kib=1862, wall_s=5, bytes=120,
                          heartbeat_profile=O.digest(profile))
            self.assertEqual(O.stage(folder, record)["sampled_hb"], 5)
            with self.assertRaisesRegex(ValueError, "wrong RSS"):
                O.stage(folder, dict(record, peak_kib=1861))
            with self.assertRaisesRegex(ValueError, "invalid wall time"):
                O.stage(folder, dict(record, wall_s=0))
            profile.write_text('{"threads":[]}')
            with self.assertRaisesRegex(ValueError, "changed"):
                O.stage(folder, record)
            self.assertIsNone(O.stage(folder, dict(record, heartbeat_profile=O.digest(profile)))["sampled_hb"])
            rss.write_text("0\n1862\n")
            with self.assertRaisesRegex(ValueError, "wrong RSS"):
                O.stage(folder, record)
            rss.unlink()
            with self.assertRaisesRegex(ValueError, "missing RSS"):
                O.stage(folder, record)

    def test_sources(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p / "Theseus.lean").write_text("example : True := trivial\n")
            files = {"Theseus.lean": O.digest(p / "Theseus.lean")}
            data = dict(plan=dict(cases=[]), baseline=O.read(O.M.INVENTORY)["baseline"], files=files)
            outer = O.M.ROOT
            with O.meter_source(p):
                O.sources(data, {})
                with self.assertRaisesRegex(ValueError, "inventory"):
                    O.sources(dict(data, files={}), {})
                (p / "Theseus.lean").write_text("-- moved\n")
                with self.assertRaisesRegex(ValueError, "different meter source"):
                    O.sources(data, {})
            self.assertEqual(outer, O.M.ROOT)


def evidence(cost, legacy, framework, launch):
    case = unittest.TestCase()
    result = O.report(cost, legacy, framework, launch)
    guide = result["guidance"]
    case.assertEqual(guide["plan_hints"], dict(lines=18, tokens=258))
    case.assertEqual(guide["selected_union"], dict(lines=62, tokens=862))
    case.assertEqual(guide["invariant_union"], dict(lines=157, tokens=2843))
    case.assertEqual([result["timing"][arm]["stages"] for arm in O.ARMS], [372, 378])
    case.assertIn("Range.sweep", O.markdown(result))
    case.assertEqual(O.markdown(result), O.markdown(json.loads(json.dumps(result, sort_keys=True))))
    current = O.read(framework / "inputs.json")
    graph = O.graph_at(cost)
    name = "Theseus.Applications.Range.sweep"
    with patch.object(O, "ANNOTATIONS", {"mini.body": {name: "wrong root"}}):
        with case.assertRaisesRegex(ValueError, "unreachable annotation"):
            O.guidance(cost, current)
    path, kind, _, end, deps = graph[name]
    graph[name] = (path, kind, 1, end, deps)
    with patch.object(O, "graph_at", return_value=graph):
        with case.assertRaisesRegex(ValueError, "unbilled annotation"):
            O.guidance(cost, current)
    changed = deepcopy(current)
    changed["files"][path] = "wrong"
    with case.assertRaisesRegex(ValueError, "cost and current arm differ"):
        O.guidance(cost, changed)
    print("Two serial arms, 750 stages and eight annotated ranges checked")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, nargs=4, metavar=("COST", "LEGACY", "FRAMEWORK", "LAUNCH"))
    args = parser.parse_args()
    if args.evidence:
        evidence(*args.evidence)
    else:
        unittest.main(argv=[sys.argv[0]])
