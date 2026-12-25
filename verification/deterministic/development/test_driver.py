"""Small negative checks. Never write to completed runs or project objects."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import driver
import catalog as c
import replay
from checkpoints import Journal


class Registration(unittest.TestCase):
    def test_coverage(self):
        full = c.inventory()
        self.assertEqual(list(full), list(c.PLAN))
        self.assertEqual([name for name, plan in full.items() if "Program" in plan["order"]],
                         ["propagation"])
        for plan in full.values():
            for i, name in enumerate(plan["order"]):
                self.assertNotIn(name, plan["order"][:i])
                for dep in plan["graph"][name]["imports"]:
                    if dep in plan["order"]:
                        self.assertLess(plan["order"].index(dep), i)
        self.assertFalse(c.manifest(list(c.SMOKE))["complete"])

    def test_duplicate_and_unknown(self):
        with self.assertRaises(ValueError):
            driver.selection(argparse.Namespace(case=["tree", "tree"]))
        with self.assertRaises(ValueError):
            c.case("unregistered")

    def test_finite_plan_only(self):
        plan = c.case("finite")
        order, graph = plan["order"], plan["graph"]
        self.assertLess(order.index("StackClient"), order.index("StackProvider"))
        with self.assertRaisesRegex(ValueError, "exposed"):
            c.interfaces("finite", graph, order[::-1])
        graph["StackModel"]["imports"].append("StackProvider")
        with self.assertRaisesRegex(ValueError, "unexpectedly imports"):
            c.interfaces("finite", graph, order)
        plan = c.case("finite")
        plan["graph"]["StackWitness"]["imports"].append("StackLink")
        with self.assertRaisesRegex(ValueError, "StackWitness unexpectedly imports"):
            c.interfaces("finite", plan["graph"], order)

    def test_require_all_acks(self):
        mods = c.case("tree-stack")["order"]
        lines = [f"replaying {m}" for m in mods]
        replay.replay.replay_outputs(lines, mods)
        for bad in (lines[:-1], lines * 2, [*lines, "replaying Extra"]):
            with self.assertRaises(ValueError):
                replay.replay.replay_outputs(bad, mods)

    def test_unfinished(self):
        for line in ("declaration uses 'sorry'", "depends on axioms: [sorryAx]"):
            with self.assertRaisesRegex(ValueError, "unfinished proof"):
                replay.verify_compile("compile-TreeStack", [line])

    def test_matching(self):
        import json
        import matching as m
        checks = m.endpoints()
        self.assertEqual(len(set(checks)), 30)
        replay.verify_compile("compile-MatchAudit", checks)
        for altered in (checks[:-1], checks + checks[-1:], checks[::-1]):
            with self.assertRaisesRegex(ValueError, "endpoints"):
                replay.verify_compile("compile-MatchAudit", altered)
        for shape, count in (("Queue", 23), ("Unique", 25)):
            tag = "compile-Match" + shape
            claims = m.axioms(shape)
            self.assertEqual(len(set(claims)), count)
            recipe = m.recipe(shape)
            line = json.dumps(recipe, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
            replay.verify_compile(tag, [line, *claims])
            for bad in (line.replace('"path":[0,0]', '"path":[1,0]'),
                        line.replace(recipe["remaining"], "emp"), '{"limit":0,' + line[1:]):
                with self.assertRaisesRegex(ValueError, "matching trace"):
                    replay.verify_compile(tag, [bad, *claims])
            for bad in (claims[:-1], [*claims, claims[0]], [claims[1], *claims[1:]]):
                with self.assertRaisesRegex(ValueError, "matching axioms"):
                    replay.verify_compile(tag, [line, *bad])

    def test_inventory(self):
        plan = c.case("tree-stack")
        root = Path("/objects")
        lines = [f"{m}\t{root / c.obj(m)}\t1\t{' '.join(d['imports'])}"
                 for m, d in plan["graph"].items()]
        replay.graph(lines, root, plan)
        for bad in (lines[:1], [*lines, lines[0]], [lines[0].replace("/objects", "/else"), lines[1]],
                    [lines[0], lines[1] + " Other"]):
            with self.assertRaises(ValueError):
                replay.graph(bad, root, plan)

    def test_interrupted(self):
        with TemporaryDirectory() as temp:
            path = Path(temp).resolve()
            interrupted = Journal(path, {}, driver.Snapshot, writing=True)
            attempt, _ = interrupted.lookup("tree-stack", {})
            (attempt.path / "attempt.log").write_text("before interruption")
            with self.assertRaisesRegex(ValueError, "requires resume"):
                Journal(path, {}, driver.Snapshot)
            resumed = Journal(path, {}, driver.Snapshot, writing=True)
            retry, _ = resumed.lookup("tree-stack", {})
            self.assertEqual(retry.index, 1)
            (retry.path / "attempt.log").write_text("second attempt")
            resumed.finish(retry, "ok", {"case": "tree-stack"})
            reader = Journal(path, {}, driver.Snapshot)
            self.assertEqual(reader.lookup("tree-stack", {})[0], retry)
            reader.check_complete()
            self.assertTrue((attempt.path / "attempt.log").exists())
            with self.assertRaises(ValueError):
                Journal(path, {"revision": "different"}, driver.Snapshot)

    def test_changed_artifact(self):
        with TemporaryDirectory() as temp:
            path = Path(temp).resolve()
            writer = Journal(path, {}, driver.Snapshot, writing=True)
            trial, _ = writer.lookup("tree-stack", {})
            obj = trial.path / "objects"
            obj.mkdir()
            file = obj / "TreeStack.olean"
            file.write_bytes(b"original")
            writer.finish(trial, "ok", {"case": "tree-stack"})
            file.write_bytes(b"stale")
            with self.assertRaisesRegex(ValueError, "stale artifact"):
                Journal(path, {}, driver.Snapshot).lookup("tree-stack", {})
            with self.assertRaisesRegex(ValueError, "missing artifact"):
                replay.exact_dir(obj, ["TreeStack.olean", "Tree.olean"])
            with self.assertRaisesRegex(ValueError, "unregistered artifact"):
                replay.exact_dir(obj, [])
            (obj / "Extra.olean").symlink_to(file)
            with self.assertRaises(ValueError):
                replay.exact_dir(obj, ["TreeStack.olean", "Extra.olean"])


if __name__ == "__main__":
    unittest.main()
