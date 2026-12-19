"""Small acceptance-driver controls. No campaigns, project builds or networking."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_accept as driver
import framework_accept_plan as plan
import logic_tutorial


def tiny(name, step):
    log = step.call(sys.executable, "-I", "-c", "print('probe')")
    return {"stage": name, "line": log.read_text().strip()}


class Acceptance(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(len(plan.STAGES), len(set(plan.STAGES)))
        self.assertEqual(len(plan.manifest(Path.cwd())), 309)
        self.assertEqual(len(list(plan.extra_imports())), 12)
        self.assertEqual(len(plan.REPLAY), 9)
        self.assertEqual(len(plan.GROUPS), 6)
        for group in plan.REPLAY:
            self.assertLess(plan.STAGES.index("replay-" + group), plan.STAGES.index("aggregate"))
        for group in plan.GROUPS:
            self.assertLess(plan.STAGES.index("fresh-replay-" + group), plan.STAGES.index("fresh-aggregate"))

    def test_tutorial_builds_interface_imports(self):
        built = set()

        def stop(argv, **options):
            if argv[:3] == ("lake", "--no-cache", "build"):
                built.update(argv[3:])
            if argv[-1] == "tests/LogicInterface.lean":
                raise StopIteration

        with (TemporaryDirectory() as temp, patch.object(logic_tutorial, "run", stop),
              patch.object(logic_tutorial, "print", create=True), self.assertRaises(StopIteration)):
            logic_tutorial.reproduce(Path.cwd(), Path(temp))
        for line in Path("tests/LogicInterface.lean").read_text().splitlines():
            if line.startswith("import Theseus."):
                self.assertIn(line.split()[1], built)

    def test_ordinary_counts(self):
        with TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "tests").mkdir()
            (work / "tests/Audit.lean").write_text("#print axioms foo\n")
            c = SimpleNamespace(src=work, call=lambda *args: work / "ordinary.log")
            lines = ["Audited 1 declarations and 1 C++ proof scripts", *plan.ORDINARY]
            (work / "ordinary.log").write_text("\n".join(lines))
            self.assertEqual(plan.suite(c, False)["claims"], 1)
            for i, text in enumerate(("frontend: 0", "CLI passed 0", "Exploration passed 0"), 1):
                changed = list(lines)
                changed[i] = text
                (work / "ordinary.log").write_text("\n".join(changed))
                with self.assertRaisesRegex(ValueError, "changed ordinary inventory"):
                    plan.suite(c, False)

    def test_control_assignment(self):
        self.assertEqual(set(plan.CONTROL_NAMES), set(plan.DENOMINATORS))
        for seed in plan.SEEDS:
            rows = [r for r in plan.manifest(Path.cwd()) if r["seed"] == seed]
            results = [{"controls": plan.launch_controls(r)} for r in rows]
            self.assertEqual(plan.validate_controls(rows, results), 71)
            controls = results[0]["controls"]
            controls[-1] = controls[0]
            with self.assertRaisesRegex(ValueError, "launch controls changed"):
                plan.validate_controls(rows, results)
        first = dict(family="reference", index="0", kind="draw")
        self.assertIn("range", plan.launch_controls(first))
        self.assertEqual(plan.launch_controls(dict(first, kind="edge")), [])
        self.assertEqual(plan.launch_controls(dict(first, index="1")), [])

    def test_environment(self):
        injected = ("EPHYRA_REPLAY", "EPHYRA_TESTS", "EPHYRA_REGRESSIONS_DIR", "EPHYRA_SEED",
                    "LEAN_PATH", "THESEUS", "THESEUS_PROJECT", "CARGO_TARGET_DIR", "PYTHONPATH")
        with patch.dict(os.environ, dict.fromkeys(injected, "unrelated")):
            self.assertFalse(set(injected) & driver.environment().keys())

    def test_seals(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "source"
            path.write_bytes(b"first")
            tree = driver.Tree()
            first = tree.snapshot(root)
            path.write_bytes(b"other")
            self.assertNotEqual(first, tree.snapshot(root))
            (root / ".lake").mkdir()
            second = tree.snapshot(root)
            (root / ".lake/cache.olean").write_text("stale")
            self.assertNotEqual(second, tree.snapshot(root))
            self.assertEqual(second, tree.snapshot(root, sources=True))

    def test_resume(self):
        with (TemporaryDirectory() as temp,
              patch.object(plan, "STAGES", ["tiny", "next"]),
              patch.object(plan, "execute", tiny),
              patch.object(driver, "validate_sources")):
            root = Path(temp)
            (root / "current").mkdir()
            state = dict(attempts=[], finished=False, pending=["gate"])
            self.assertEqual(driver.run(root, state, driver.Tree(), "tiny", False), 0)
            record, = state["attempts"]
            self.assertEqual(record["result"]["line"], "probe")
            with patch.object(driver.subprocess, "Popen", side_effect=AssertionError("reran a command")):
                self.assertEqual(driver.run(root, state, driver.Tree(), "tiny", True), 0)
                with self.assertRaisesRegex(ValueError, "no successful evidence"):
                    driver.run(root, state, driver.Tree(), "next", True)
            self.assertEqual(driver.run(root, state, driver.Tree(), None, False), 2)
            self.assertTrue(state["finished"])
            for field, bad in (("stage", "next"), ("status", "failed"), ("result", {})):
                changed = deepcopy(state)
                changed["attempts"][0][field] = bad
                with self.assertRaises(ValueError):
                    driver.prefix(changed, root, driver.Tree())
            for key, value in (("argv", []), ("settings", {}), ("code", 1)):
                changed = deepcopy(state)
                changed["attempts"][0]["commands"][0][key] = value
                with self.assertRaises(ValueError):
                    driver.prefix(changed, root, driver.Tree())
            with self.assertRaises(ValueError):
                driver.prefix(dict(state, attempts=state["attempts"][1:]), root, driver.Tree())
            (root / record["path"] / "000.log").write_text("modified")
            with self.assertRaisesRegex(ValueError, "changed evidence"):
                driver.prefix(state, root, driver.Tree())

    def test_retained_failures(self):
        def fail_once(name, step):
            if step.record["path"] == "000-probe":
                step.call(sys.executable, "-I", "-c", "raise SystemExit(1)")
            return tiny(name, step)

        for interrupted in (False, True):
            with (TemporaryDirectory() as temp, patch.object(plan, "STAGES", ["probe"]),
                  patch.object(plan, "execute", fail_once), patch.object(driver, "validate_sources")):
                root = Path(temp)
                (root / "current").mkdir()
                state = dict(attempts=[], finished=False, pending=[])
                with self.assertRaisesRegex(ValueError, "failed or changed command"):
                    driver.run(root, state, driver.Tree(), None, False)
                if interrupted:
                    state["attempts"][0] = dict(path="000-probe", stage="probe", status="running", commands=[])
                self.assertEqual(driver.run(root, state, driver.Tree(), None, False), 0)
                self.assertEqual(state["attempts"][0]["status"], "failed")
                (root / "000-probe/000.log").write_text("changed")
                with self.assertRaisesRegex(ValueError, "changed evidence"):
                    driver.run(root, state, driver.Tree(), None, True)

    def test_failure(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "current").mkdir()
            record = dict(path="probe", commands=[])
            step = driver.Step(root, record, {}, False)
            with self.assertRaisesRegex(ValueError, "failed or changed command"):
                step.call(sys.executable, "-I", "-c", "raise SystemExit(3)")
            commands = json.loads((step.out / "commands.json").read_text())
            self.assertEqual(commands[0]["code"], 3)


if __name__ == "__main__":
    unittest.main()
