"""Deterministic measurement controls. --pilot DIR also checks real Lean evidence."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import framework_measure as meter

PILOT = meter.read(ROOT / "verification/measurement-pilot.json")
REFERENCE = meter.read(ROOT / "verification/measurement-reference.json")
DIRECT = meter.read(ROOT / "verification/measurement-direct.json")
INVENTORY = meter.read(meter.INVENTORY)


class Controls(unittest.TestCase):
    def test_full_recipes(self):
        plan = meter.read(ROOT / "verification/measurement-framework.json")
        tasks = meter.validate_plan(plan, INVENTORY)
        self.assertEqual((len(tasks), len(plan["cases"])), (21, 27))
        for case in plan["cases"]:
            for attempt in case["attempts"]:
                steps = list(meter.commands(case, attempt))
                self.assertEqual(steps[-1][0], "audit")
                self.assertIn("proof", [stage for stage, _, _ in steps])
        changed = deepcopy(plan)
        row = next(c for c in changed["cases"] if c["id"] == "queue.client.a")
        row["attempts"][0]["class"] = "contract"
        with self.assertRaisesRegex(ValueError, "not a common invocation|invalid automatic"):
            meter.validate_plan(changed, INVENTORY)
        with patch.object(Path, "read_text", return_value="set_option maxHeartbeats 4000000 in"):
            with self.assertRaisesRegex(ValueError, "overridden budget"):
                list(meter.commands(case, attempt))

    def test_support_client(self):
        tasks = meter.comparison(INVENTORY)
        old = next(row for row in meter.read(meter.LEGACY)["cases"] if row["id"] == "cell.body")
        client = "Theseus.Library.Concurrent.Cell.verify"
        module = "Theseus.Library.Concurrent.CellClient"
        body = tasks["cell.body"]["theorems"]
        requires = ["New.caller" if n == client else f"New.op{body.index(n)}" if n in body else n
                    for n in old["requires"]]
        data = {"id": "cell.client", "claim": "New.caller"}
        case = dict(old, launch_link=old["link"], launch_module=old["link_module"],
                    link="New.link", link_barrier=[old["link_module"], module],
                    link_exclude=[old["link"], client, *body], requires=requires,
                    support_clients={client: data})
        def check(item):
            rows = [dict(item, target=n, attempts=[dict(claim=f"New.op{i}")])
                    for i, n in enumerate(body)]
            meter.migration(item, old["attempts"][0], dict(cases=rows), tasks)
        check(case)
        with self.assertRaisesRegex(ValueError, "unrelated support client"):
            check(dict(case, support_clients={client: dict(data, id="queue.client.a")}))
        with self.assertRaisesRegex(ValueError, "missing support caller barrier"):
            check(dict(case, link_barrier=case["link_barrier"][:1]))
        with self.assertRaisesRegex(ValueError, "missing support caller ban"):
            check(dict(case, requires=[*requires, client]))

    def test_shared_provider_link(self):
        rows = meter.read(meter.LEGACY)["cases"]
        tasks = meter.comparison(INVENTORY)
        for ident in ("unique.client.b", "queue.client.b", "search.client.pointer"):
            original, = (c for c in rows if c["id"] == ident)
            provider, = (c for c in rows if tasks[c["id"]]["kind"] == "body"
                         and c["target"] in original["requires"])
            self.assertNotEqual(provider["link"], original["link"])
            old = provider["target"]
            previous_module = provider["attempts"][0]["module"]
            body = dict(provider, launch_link=provider["link"], attempts=[dict(claim="New.provider")])
            caller = dict(original, launch_link=original["link"], launch_module=original["link_module"],
                          link="New.link", link_barrier=[original["link_module"], previous_module],
                          link_exclude=[original["link"], original["target"], old],
                          requires=[name if name != old else "New.provider" for name in original["requires"]])

            def check(item=caller, operation=body, inventory=tasks):
                meter.migration(item, item["attempts"][0], dict(cases=[operation, item]), inventory)

            check()
            with self.assertRaisesRegex(ValueError, "inconsistent replacement"):
                check(dict(caller, requires=original["requires"]))
            with self.assertRaisesRegex(ValueError, "inconsistent replacement"):
                check(operation=dict(body, attempts=body["attempts"] + [dict(claim="Other.provider")]))
            with self.assertRaisesRegex(ValueError, "missing previous implementation ban"):
                check(dict(caller, link_exclude=caller["link_exclude"][:-1]))
            with self.assertRaisesRegex(ValueError, "missing previous implementation ban"):
                check(dict(caller, requires=caller["requires"] + [old]))
            with self.assertRaisesRegex(ValueError, "missing previous implementation ban"):
                check(dict(caller, link_barrier=[original["link_module"]]))
            with self.assertRaisesRegex(ValueError, "unrelated implementation"):
                unrelated = deepcopy(tasks)
                unrelated[ident]["family"] = "Another family"
                check(inventory=unrelated)
            with self.assertRaisesRegex(ValueError, "missing launch dependency"):
                check(operation=provider)

    def test_frozen_extraction(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root / "base"
            original.mkdir()
            src, dst = "Input.lean", "Shared.lean"
            (original / src).write_text(
                "import A\n\ndef x := 1\n\ntheorem identity : x = 1 := rfl\n")
            (root / src).write_text(
                "import A\nimport Shared\n\ntheorem identity : x = 1 := rfl\n")
            (root / dst).write_text("import A\n\ndef x := 1\n")
            inventory = {"files": {src: meter.digest(original / src)}}

            def check(lines=(3, 3)):
                h = meter.digest(root / src)
                k = meter.digest(root / dst)
                move = {"lines": lines, "to": dst, "sha256": k}
                plan = {"extractions": {src: {"sha256": h, "moves": [move]}}}
                files = {src: h}
                meter.extracted(src, plan, inventory, files)
                self.assertEqual(files, {src: h, dst: k})

            with patch.object(meter, "ROOT", root), patch.dict(os.environ, {"THESEUS_BASELINE": str(original)}):
                check()
                with self.assertRaisesRegex(ValueError, "invalid move"):
                    check((0, 4))
                (root / dst).write_text("import A\n\ndef x := 2\n")
                with self.assertRaisesRegex(ValueError, "missing move"):
                    check()
                (root / dst).write_text("import A\n\ndef x := 1\n")
                (root / src).write_text("import Shared\n\ntheorem identity : x = x := rfl\n")
                with self.assertRaisesRegex(ValueError, "edited predecessor"):
                    check()
                (original / src).write_text("theorem identity : True := trivial\n")
                with self.assertRaisesRegex(ValueError, "wrong launch source"):
                    check()

    def test_launch_fixture_replay(self):
        legacy = meter.read(meter.LEGACY)
        original, = [c for c in legacy["cases"] if c.get("link_fixture")]
        changed = dict(original)
        changed["launch_link"] = changed.pop("link")
        changed["launch_module"] = changed.pop("link_module")
        fixture = changed.pop("link_fixture")
        changed.update(link="Another.new", link_module="Another")
        self.assertEqual(meter.launch_fixture(changed), fixture)
        commands = list(meter.commands(changed, changed["attempts"][0]))
        self.assertEqual([x[0] for x in commands][-3:], ["link", "launch-fixture", "audit"])
        self.assertEqual(commands[-2][2], str(meter.module_file(changed["launch_module"]).with_suffix(".olean")))

    def test_tokenizer(self):
        def tokens(src, suffix=".lean"):
            return meter.WORD.findall(meter.strip_comments(src, suffix))
        self.assertEqual(tokens("x→ /- a /- b -/ c -/ φ -- hi\n:=h"), tokens(" x → φ := h"))
        self.assertEqual(tokens('x "--foo/-bar" --foo'), tokens('x "--foo/-bar"'))
        self.assertEqual(tokens('x = "#" # y', ".py"), tokens('x="#"'))
        self.assertEqual(tokens("x/* a /* b */ c */y//z", ".rs"), ["x", "y"])

    def test_overlap_and_costs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            file = root / "Example.lean"
            file.write_text("a\nb\nc\nd\n-- comment\n")
            def charge(cat, a, b):
                return dict(category=cat, path=file.name, lines=[a, b])
            task = dict(kind="body", family="F", capability="P", corpus="comparison")
            data = dict(baseline="test", tasks=[
                dict(task, id="a", cost=[charge("proof", 1, 2)]),
                dict(task, id="b", cost=[charge("proof", 2, 3), charge("model", 4, 5)])],
                files={file.name: meter.digest(file)}, shared=[])
            before = meter.effort(data, root)
            self.assertEqual(before["family"]["body"]["F"]["mechanical"]["tokens"], 3)
            self.assertEqual(before["exclusive"]["a"]["proof"]["tokens"], 1)
            self.assertEqual(before["combined"]["authored"], {"lines": 5, "tokens": 4})
            new = dict(files=data["files"], costs={"a": [charge("hint", 1, 1)]}, shared=[])
            with self.assertRaisesRegex(ValueError, "denominator"):
                meter.effort(data, root, new)
            new["costs"]["b"] = [charge("adapter", 2, 2)]
            delta = meter.reductions(before, meter.effort(data, root, new))
            self.assertEqual(delta["family"]["body"]["median"]["mechanical"], 1 / 3)
            new["costs"]["b"] = [charge("shared", 2, 2)]
            with self.assertRaisesRegex(ValueError, "category"):
                meter.effort(data, root, new)
            new["costs"]["b"] = [charge("proof", 1, 2)]
            with self.assertRaisesRegex(ValueError, "conflicting"):
                meter.effort(data, root, new)
            file.write_text("changed")
            with self.assertRaisesRegex(ValueError, "stale"):
                meter.effort(data, root)

    def test_invocation(self):
        valid = "import API\nnamespace A\ntheorem t : P := by cpp_client\nend A\n"
        self.assertTrue(meter.explicit_invocation(valid, "A.t", "client"))
        for script in (valid + "theorem t' : Q := by exact q",
                       valid.replace("cpp_client", "exact old -- cpp_client"),
                       valid.replace("cpp_client", "cpp_client <;> simp"),
                       valid.replace("cpp_client", "cpp_verify")):
            self.assertFalse(meter.explicit_invocation(script, "A.t", "client"))
        body = "theorem t (h : Header.Linked lib p) : P := by cpp_verify using h"
        self.assertTrue(meter.explicit_invocation(body, "t", "body"))
        self.assertFalse(meter.explicit_invocation(body + "x", "t", "body"))

    def test_inventory(self):
        tasks = meter.comparison(INVENTORY)
        self.assertEqual(sum(len(t["theorems"]) for t in tasks.values()), 27)
        frozen = meter.read(ROOT / "verification/baseline-effort.json")
        self.assertEqual(set(frozen["tasks"]), tasks.keys())
        self.assertEqual(len(tasks), 21)
        self.assertEqual(frozen["baseline"], INVENTORY["baseline"])
        meter.validate_plan(PILOT, INVENTORY)
        with self.assertRaisesRegex(ValueError, "denominator"):
            meter.validate_plan(dict(PILOT, scope="comparison"), INVENTORY)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            meter.validate_plan(dict(PILOT, cases=PILOT["cases"] * 2), INVENTORY)
        changed = deepcopy(PILOT)
        changed["cases"][0]["program"] = "NotFromSource"
        with self.assertRaisesRegex(ValueError, "unbound"):
            meter.validate_plan(changed, INVENTORY)
        changed = deepcopy(PILOT)
        changed["cases"][0]["attempts"][0]["class"] = "contract"
        with self.assertRaisesRegex(ValueError, "predecessor|invalid automatic"):
            meter.validate_plan(changed, INVENTORY)

    def test_comparison(self):
        legacy = meter.read(ROOT / "verification/measurement-legacy.json")
        meter.validate_plan(legacy, INVENTORY)
        for case in legacy["cases"]:
            self.assertEqual([a["class"] for a in case["attempts"]], ["legacy"])
            self.assertTrue(case["eligible"])
            commands = list(meter.commands(case, case["attempts"][0]))
            outputs = [file for _, _, file in commands if file]
            self.assertEqual(len(outputs), len(set(outputs)))
            if case.get("link_fixture"):
                fixture = ROOT / meter.module_file(case["link_module"])
                self.assertEqual(meter.digest(fixture), case["link_fixture"])
        partial = deepcopy(legacy)
        partial["cases"].pop(0)
        with self.assertRaisesRegex(ValueError, "denominator"):
            meter.validate_plan(partial, INVENTORY)
        changed = deepcopy(legacy)
        changed["cases"][0]["eligible"] = False
        with self.assertRaisesRegex(ValueError, "eligibility"):
            meter.validate_plan(changed, INVENTORY)
        changed = deepcopy(legacy)
        changed["cases"][0]["link_task"] = "queue.link.a"
        with self.assertRaisesRegex(ValueError, "unrelated link"):
            meter.validate_plan(changed, INVENTORY)
        selection = next(c for c in changed["cases"] if c["id"] == "search.client.pointer")
        selection["imports"][0]["flags"].append("--write")
        with self.assertRaisesRegex(ValueError, "read-only"):
            meter.validate_plan(dict(scope="pilot", cases=[selection]), INVENTORY)

    def test_failures(self):
        self.assertEqual(meter.classify({"stage": "proof", "timeout": False},
                                       "error: unsolved goals"), "unresolved obligation")
        self.assertEqual(meter.classify({"stage": "proof", "timeout": True},
                                       "error: unsolved goals"), "timeout")
        row = dict(id="x", family="f", target="T", sources="a", eligible=True, shape="s",
                   structure="new", attempt=0, automatic=False, wall_s=1, peak_kib=42)
        row.update({"pass": "fresh", "class": "specifications", "failure": "proof",
                    "outcome": "unresolved obligation"})
        repaired = dict(row, attempt=1, failure=None, outcome="complete proof")
        result = meter.summary([row, repaired], "pilot")
        self.assertEqual(result["all"]["assisted_completions"], 1)
        self.assertEqual(result["all"]["automatic_tasks"], 0)
        self.assertEqual(result["all"]["first"], {"unresolved obligation": 1})

    @patch.object(meter, "ROOT", ROOT)
    def test_migration(self):
        meter.validate_plan(REFERENCE, INVENTORY)
        for case in REFERENCE["cases"]:
            attempt = case["attempts"][0]
            steps = [stage for stage, _, _ in meter.commands(case, attempt)]
            self.assertEqual("adapter" in steps, "adapter" in attempt)
            if "adapter" in steps:
                self.assertLess(steps.index("proof"), steps.index("adapter"))
                self.assertLess(steps.index("adapter"), steps.index("link"))
        for field, message in (("exclude", "lost launch exclude"),
                               ("barrier", "lost launch barrier"),
                               ("adapter_module", "separate open module")):
            changed = deepcopy(REFERENCE)
            attempt = changed["cases"][0]["attempts"][0]
            if field == "exclude":
                attempt[field].remove("Theseus.Logic.reference_client")
            elif field == "barrier":
                attempt[field].remove("Theseus.Logic.Witnesses")
            else:
                attempt[field] = attempt["module"]
            with self.assertRaisesRegex(ValueError, message):
                meter.validate_plan(changed, INVENTORY)
        for field, dep, message in (("requires", "Theseus.Applications.bump_spec",
                                    "missing launch dependency"),
                                   ("link_exclude", "Theseus.Logic.reference_bump",
                                    "missing old body ban")):
            changed = deepcopy(REFERENCE)
            changed["cases"][-1][field].remove(dep)
            with self.assertRaisesRegex(ValueError, message):
                meter.validate_plan(changed, INVENTORY)
        changed = deepcopy(REFERENCE)
        changed["cases"] = changed["cases"][:1]
        with self.assertRaisesRegex(ValueError, "incomplete pilot bundle"):
            meter.pilot_effort(changed, INVENTORY, ROOT)
        changed = deepcopy(REFERENCE)
        changed["charges"]["costs"]["reference.client"].pop()
        with self.assertRaisesRegex(ValueError, "uncharged module"):
            meter.pilot_effort(changed, INVENTORY, ROOT)

    @patch.object(meter, "ROOT", ROOT)
    def test_followup(self):
        meter.validate_plan(DIRECT, INVENTORY)
        for old, new in zip(REFERENCE["cases"], DIRECT["cases"], strict=True):
            for field in ("id", "target", "shape", "eligible", "imports", "launch_link"):
                self.assertEqual(old[field], new[field])
        before = REFERENCE["cases"][-1]["attempts"][0]
        after = DIRECT["cases"][-1]["attempts"][0]
        self.assertNotIn("adapter", after)
        for name in ("claim", "adapter"):
            self.assertIn(before[name], after["exclude"])
            self.assertIn(before[name], DIRECT["cases"][-1]["link_exclude"])
        for mod in ("module", "adapter_module"):
            self.assertIn(before[mod], after["barrier"])
            self.assertIn(before[mod], DIRECT["cases"][-1]["link_barrier"])
        changed = deepcopy(DIRECT)
        changed["cases"][-1]["attempts"][0]["module"] = before["adapter_module"]
        with self.assertRaisesRegex(ValueError, "not a common invocation"):
            meter.validate_plan(changed, INVENTORY)


def pilot(directory):
    """Reject edited reports and a genuine link against the wrong caller."""
    def report(folder):
        return meter.measure(PILOT, INVENTORY, folder, False)

    test = unittest.TestCase()
    test.assertEqual(report(directory)["all"]["completed_tasks"], 1)
    with TemporaryDirectory() as tmp:
        copy = Path(tmp) / "evidence"
        shutil.copytree(directory, copy, symlinks=True)
        folder = copy / "000-0-fresh"
        for file, change, message in (
            (copy / "summary.json", lambda d: d["rows"].pop(), "inconsistent"),
            (copy / "summary.json", lambda d: d["rows"][0].update(automatic=True), "inconsistent"),
            (folder / "stages.json", lambda d: d.pop(), "missing audit"),
            (folder / "stages.json", lambda d: d[-1].update(returncode=1), "inconsistent"),
        ):
            value = meter.read(file)
            change(value)
            file.write_text(json.dumps(value))
            with test.assertRaisesRegex(ValueError, message):
                report(copy)
            shutil.copyfile(directory / file.relative_to(copy), file)
        case = deepcopy(PILOT["cases"][0])
        task = meter.comparison(INVENTORY)[case["id"]]
        case["requires"].append("Theseus.Library.Queue.clientB")
        code = meter.audit_source(case, case["attempts"][0], task)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env.pop("LEAN_PATH", None)
        ambient = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                          cwd=meter.ROOT, env=env, text=True).strip()
        env["LEAN_PATH"] = f"{folder}:{ambient}"
        result = subprocess.run(["lean", "-j1", "--stdin"], input=code, text=True, env=env,
                                cwd=meter.ROOT, capture_output=True, timeout=meter.SECONDS)
        test.assertNotEqual(result.returncode, 0)
        test.assertIn("link no longer uses Theseus.Library.Queue.clientB", result.stdout)
    print("Rejected incomplete evidence, false automation, failed audit and wrong source link")


def reference(directory, direct=False):
    """Run mutations against the actual checked proof environment after the trial."""
    plan = DIRECT if direct else REFERENCE
    report = meter.measure(plan, INVENTORY, directory, False)
    test = unittest.TestCase()
    test.assertEqual(report["all"]["automatic_tasks"], 1 if direct else 0)
    test.assertEqual(report["all"]["common_invocations_closed"], 2)
    test.assertEqual(report["all"]["completed_with_adapter"], 1 if direct else 2)
    test.assertEqual(report["all"]["completed_tasks"], 2)
    for row in report["rows"]:
        test.assertEqual(row["automatic"], direct and row["kind"] == "client")
    tasks = meter.comparison(INVENTORY)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    ambient = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      cwd=meter.ROOT, env=env, text=True).strip()
    for i, field, value, error in (
        (0, "launch_link", "Theseus.Logic.reference_bump", "Type mismatch"),
        ((0, "adapter_module", "Theseus.Applications.Increment", "wrong trial module")
         if direct else
         (2, "adapter_module", "Theseus.Applications.ReferenceClient", "wrong trial module")),
        (2, "link_exclude", "Theseus.Applications.reference_bump",
         "depends on Theseus.Applications.reference_bump"),
    ):
        case = deepcopy(plan["cases"][i])
        attempt = case["attempts"][0]
        if field == "link_exclude":
            case[field].append(value)
        elif field in case:
            case[field] = value
        else:
            attempt[field] = value
        code = meter.audit_source(case, attempt, tasks[case["id"]])
        env["LEAN_PATH"] = f"{directory / f'{i:03d}-0-fresh'}:{ambient}"
        result = subprocess.run(["lean", "-j1", "--stdin"], input=code, text=True, env=env,
                                cwd=meter.ROOT, capture_output=True, timeout=meter.SECONDS)
        test.assertNotEqual(result.returncode, 0)
        test.assertIn(error, result.stdout)
    print("Rejected a changed link type, wrong adapter module and prohibited implementation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", type=Path)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--direct", type=Path)
    args = parser.parse_args()
    if args.pilot:
        pilot(args.pilot.resolve())
    if args.reference:
        reference(args.reference.resolve())
    if args.direct:
        reference(args.direct.resolve(), direct=True)
    unittest.main(argv=[sys.argv[0]])
