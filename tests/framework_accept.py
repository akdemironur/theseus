"""Small acceptance-driver controls. No campaigns, project builds or networking."""
from copy import deepcopy
import json
import os
import shutil
from pathlib import Path
import py_compile
import re
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_accept as driver
import framework_accept_history as history
import framework_accept_round1 as round1
import framework_accept_plan as plan
import logic_tutorial


def tiny(name, step):
    log = step.call(sys.executable, "-I", "-c", "print('probe')")
    return {"stage": name, "line": log.read_text().strip(), "count": 1}


class Acceptance(unittest.TestCase):
    def test_standalone_imports(self):
        # The initial open-interface checks run before the full library build.
        root = Path(__file__).resolve().parents[1]
        sequence = (root / "scripts/check.sh").read_text().replace("\\\n", " ")
        seen, checked = set(), set()

        def imports(path):
            return set(re.findall(r"^(?:public )?import (Theseus(?:\.\w+)*)\b",
                                  (root / path).read_text(), re.M))

        def build(name):
            if name in seen:
                return
            seen.add(name)
            for dep in imports(name.replace(".", "/") + ".lean"):
                build(dep)

        for line in sequence.splitlines():
            if line == "lake build theseus Theseus":
                break
            if line.startswith("lake build "):
                for mod in line.split()[2:]:
                    build(mod)
            elif line.startswith("lake env lean "):
                path = line.split()[-1]
                self.assertFalse(imports(path) - seen, f"unbuilt imports for {path}")
                checked.add(path)
        self.assertTrue({"tests/LogicClients.lean", "tests/LogicInterface.lean"} <= checked)

    def test_development_selectors(self):
        import framework_development as development
        jobs = development.entries()
        self.assertEqual([e["seed"] for e in jobs.values()], list(range(84026001, 84026032)))
        self.assertEqual(jobs["orders.0"]["seed"], 84026004)
        self.assertTrue({e["seed"] for group in plan.EXTENSIONS.values() for e in group}.isdisjoint(
            e["seed"] for e in jobs.values()))
        with patch.object(plan, "EXTENSIONS", dict(reversed(list(plan.EXTENSIONS.items())))):
            with self.assertRaisesRegex(ValueError, "development seed"):
                development.entries()

    def test_fixed_replays(self):
        with TemporaryDirectory() as temp:
            tmp = Path(temp)
            for family in ("queue", "reverse", "ring"):
                root = tmp / ("fixed-client-" + family) / "case"
                sub = "000-reverse" if family == "reverse" else "000"
                (root / sub).mkdir(parents=True)
                names = "Program Use Linked Witness Audit".split()
                if family == "reverse":
                    names.extend("Adapter Body AdapterAudit LinkAudit".split())
                files = {}
                for name in names:
                    entry = dict(directory=sub)
                    for suffix in ("lean", "olean"):
                        path = root / sub / (name + "." + suffix)
                        path.write_text(f"{family}/{name}/{suffix}")
                        entry[suffix + "_sha256"] = plan.digest(path)
                    files[name] = entry
                stages = []
                for log in ("inventory.log", "kernel.log"):
                    (root / log).write_text("".join(f"replaying {m}\n" for m in names))
                    stages.append(dict(status=0, log=log, log_sha256=plan.digest(root / log)))
                stages[1]["command"] = ["leanchecker", "-v", *sorted(names)]
                graph = {name: dict(constants=1) for name in names}
                driver.write(root / "replay.json", dict(status="pass", family=family, stages=stages,
                                                        files=files, graph=graph))
            plan.fixed_replays(tmp)
            for file in ("kernel.log", "000/Use.lean", "000/Linked.olean"):
                path = root / file
                old = path.read_bytes()
                path.write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "fixed"):
                    plan.fixed_replays(tmp)
                path.write_bytes(old)
            driver.write(root / "replay.json", dict(status="pass", family="queue", stages=stages,
                                                    files=files, graph=graph))
            with self.assertRaises(ValueError):
                plan.fixed_replays(tmp)

    def test_ordinary_series(self):
        with TemporaryDirectory() as temp:
            log = Path(temp) / "ordinary.log"
            prior = "two traversals with reuse and equal payloads reached exactly 0"
            series = "Checked both cpp_series exits, five rejections, counts, list link, witnesses and replay"
            log.write_text(prior + "\n" + series)
            plan.check_ordinary_extensions(log, "owners")
            for lines in ([prior], [series], [prior, series, series]):
                log.write_text("\n".join(lines))
                with self.assertRaisesRegex(ValueError, "missing or repeated ordinary"):
                    plan.check_ordinary_extensions(log, "owners")

    def test_historical_checkout(self):
        # Three clean exports with the same dependency sources as the current checkout.
        archives, packages, ancestors = {}, [], []
        with TemporaryDirectory() as temp:
            work = Path(temp)
            current = work / "current"
            current.mkdir()
            (current / "marker").write_text("checkout")

            def git(src, *args):
                if args == ("rev-parse", "HEAD"):
                    return "head"
                if args[0] == "rev-parse":
                    return {driver.BASE: driver.TREE, history.REVISION: history.TREE,
                            plan.REVISION_V2: plan.TREE_V2}[args[1].split("^")[0]]
                if args[0] == "merge-base":
                    self.assertEqual(args[1:], ("--is-ancestor", args[2], "head"))
                    ancestors.append(args[2])
                if args[0] == "archive":
                    target = Path(args[-2])
                    archives[target.name] = args[-1]
                    with driver.tarfile.open(target, "w") as tar:
                        tar.add(current / "marker", args[-1])
                return ""

            def pin(src, *_):
                packages.append(src.name)
                return {"pin": "same"}

            with (patch.object(driver, "git", git), patch.object(driver, "packages", pin),
                  patch.object(driver, "validate_readers") as readers, patch.object(driver, "clone"),
                  patch.object(driver, "identity", return_value={})):
                tree = driver.Tree()
                state = driver.initialize(work, work, tree)
                readers.assert_called_once_with(current)
                self.assertEqual(archives, {"v1.tar": history.REVISION, "launch.tar": driver.BASE,
                                            "v2.tar": plan.REVISION_V2})
                self.assertCountEqual(ancestors, archives.values())
                self.assertEqual(packages, ["current", "launch", "v1", "v2"])
                self.assertEqual(len(state["builds"]), 4)
                self.assertEqual(len(state["sources"]), 4)
                readers.reset_mock()
                driver.validate_sources(work, state, tree, saved=True)
                readers.assert_called_once_with(current)
                for version in ("launch", "v1", "v2"):
                    with self.assertRaisesRegex(ValueError, "wrong ledger"):
                        driver.validate_sources(work, dict(state, **{version: "different"}), tree, saved=True)
                    marker = work / version / state[version]
                    self.assertEqual(marker.read_text(), "checkout")
                    marker.write_text("modified")
                    with self.assertRaisesRegex(ValueError, "source drift"):
                        driver.validate_sources(work, state, tree, saved=True)
                    marker.write_text("checkout")
                    archive = work / (version + ".tar")
                    saved = archive.read_bytes()
                    archive.write_bytes(b"stale")
                    with self.assertRaisesRegex(ValueError, version + " archive"):
                        driver.validate_sources(work, state, tree, saved=True)
                    archive.write_bytes(saved)
                with (patch.object(driver, "packages", lambda p: {"pin": "bad"} if p.name == "v2" else pin(p)),
                      self.assertRaisesRegex(ValueError, "pin drift")):
                    driver.validate_sources(work, state, tree, saved=True)
                (work / "v2/.lake").mkdir()
                (work / "v2/.lake/marker").write_text("build")
                with self.assertRaisesRegex(ValueError, "build products changed"):
                    driver.validate_sources(work, state, tree, saved=True)
                driver.validate_sources(work, state, tree, saved=False)
                driver.validate_sources(work, state, tree, saved=True)

    def test_reader_inventory(self):
        with TemporaryDirectory() as temp:
            local, clean = Path(temp) / "local", Path(temp) / "clean"
            trial = Path(history.ROUND)
            helper = trial / "assisted/shared/Model.lean"
            for rel in (*driver.DRIVERS, "Theseus.lean", helper):
                path = local / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("committed")
            shutil.copytree(local, clean)
            driver.compare_reader_inputs(local, clean)
            for rel in (trial / "initial.json", trial / "selection.json", trial / "initial-results.json",
                        trial / "paired/oracle.py", "fuzz/proof_mini.py", helper):
                path = local / rel
                self.assertTrue(path.is_file())
                path.write_text("edited")
                with self.assertRaisesRegex(ValueError, "uncommitted reader"):
                    driver.compare_reader_inputs(local, clean)
                path.write_text("committed")
            for rel in ("Caller.lean", trial / "extra/oracle.py", helper.parent / "Another.lean"):
                path = local / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("extra")
                with self.assertRaisesRegex(ValueError, "inventory drift"):
                    driver.compare_reader_inputs(local, clean)
                path.unlink()
            (local / helper).unlink()
            (local / helper).symlink_to(clean / helper)
            with self.assertRaisesRegex(ValueError, "indirect reader"):
                driver.compare_reader_inputs(local, clean)
            with patch.object(history.E, "ROOT", clean), self.assertRaisesRegex(ValueError, "evaluator root"):
                driver.validate_readers(clean)

    def test_isolated_readers(self):
        saved = sys.path[:]
        other = {name: object() for name in ("streams", "inputs", "paired", "paired.oracle")}
        with TemporaryDirectory() as temp, patch.dict(sys.modules, other):
            rounds = []
            for label in ("one", "two"):
                root = Path(temp) / label
                (root / "paired").mkdir(parents=True)
                (root / "paired/__init__.py").write_text("raise AssertionError('shadow package')")
                (root / "paired/oracle.py").write_text(f"label = '{label}'")
                source = root / "streams.py"
                source.write_text("label = 'old'")
                stamp = source.stat().st_mtime_ns
                py_compile.compile(str(source), doraise=True,
                                   invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
                source.write_text(f"label = '{label}'")
                os.utime(source, ns=(stamp, stamp))
                (root / "inputs.py").write_text("import streams, sys\nfrom paired import oracle\n"
                                                "sys.path.insert(0, 'leak')\n")
                readers = history.load_readers(root, ["streams.py", "paired/oracle.py", "inputs.py"])
                rounds.append(readers["inputs"])
            for item, label in zip(rounds, ("one", "two"), strict=True):
                self.assertEqual((item.streams.label, item.oracle.label), (label, label))
            (root / "inputs.py").write_text("import sys\nsys.path.clear()\nraise ValueError('incomplete')")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                history.load_readers(root, ["inputs.py"])
            self.assertEqual(sys.path, saved)
            for key, value in other.items():
                self.assertIs(sys.modules[key], value)

    def test_reader_origins(self):
        with patch.object(driver, "compare_reader_inputs") as compare:
            driver.validate_readers(driver.HERE)
            compare.assert_called_once_with(driver.HERE, driver.HERE)
        with patch.object(driver.subprocess, "Popen", side_effect=AssertionError("ran a process")):
            evidence, regression, streams = history.readers()
            assessment = round1.assessment_reader()
        self.assertIs(assessment.E, history.E)
        self.assertIs(regression.E, history.E)
        self.assertEqual(assessment.HERE, streams.HERE)
        self.assertIs(assessment.distribution, evidence.distribution)
        for module in history.reader_modules().values():
            self.assertIn(str(Path(module.__file__).relative_to(driver.HERE)), driver.DRIVERS)

    def test_historical_pins(self):
        with TemporaryDirectory() as temp:
            work = Path(temp)
            step = driver.Step(work, dict(stage="pins", path="pins", commands=[]), {}, False)
            with (patch.object(step, "call") as call, patch.object(plan, "manifest", return_value=[])):
                plan.execute("pins", step)
            self.assertEqual([c.kwargs["cwd"] for c in call.call_args_list if c.args[0] == "sha256sum"],
                             [work / name / "third_party/ring-span-lite"
                              for name in ("current", "launch", "v1", "v2")])

    def test_transfer_table(self):
        trials = plan.inventory()["transfer_trials"]
        self.assertEqual(len({stage for stage, *_ in trials}), len(trials))
        self.assertTrue(all(stage in plan.STAGES for stage, *_ in trials))
        originals = [v for _, folder, v, kind, mode in trials if (folder, kind, mode)
                     == ("first", "original", "first")]
        self.assertEqual(originals, [1, 2, 3])
        sample = [dict(sha256="a", lines=2, tokens=17), dict(sha256="b", lines=3, tokens=23)]
        self.assertEqual(plan.transfer_cost.totals(sample * 2),
                         dict(expanded=dict(files=4, lines=10, tokens=80),
                              distinct=dict(files=2, lines=5, tokens=40)))
        self.assertIn("scripts/framework_transfer_table.py", driver.DRIVERS)
        self.assertEqual([mode for stage, _, version, _, mode in trials
                          if stage.startswith("v3-") and version < 3],
                         ["recheck", "recheck", "recheck", "assisted"])

    def test_second_selection(self):
        r = plan.round2
        self.assertLess(plan.STAGES.index("v2-assisted"), plan.STAGES.index("v2-transfer"))
        self.assertIn("v2-transfer", plan.V2_STAGES)
        self.assertEqual(plan.inventory()["round_two"]["initial"], r.INITIAL)
        with patch.object(r, "transfer", return_value="sentinel") as transfer:
            step = object()
            self.assertEqual(plan.execute("v2-transfer", step), "sentinel")
            transfer.assert_called_once_with(step)
        with TemporaryDirectory() as tmp:
            f = Path(tmp) / "changed.json"
            f.write_text("{}")
            with self.assertRaisesRegex(ValueError, "second published report"):
                r.joined(None, None, None, f)

    def test_third_selection(self):
        r = plan.round3
        self.assertLess(plan.STAGES.index("v3-round2-assisted"), plan.STAGES.index("v3-transfer"))
        self.assertNotIn("v3-transfer", plan.V2_STAGES)
        self.assertIn("scripts/framework_accept_round3.py", driver.DRIVERS)
        path = driver.HERE / r.ROUND / "initial-results.json"
        self.assertEqual(plan.inventory()["round_three"]["initial"], driver.digest(path))
        self.assertEqual(sum(row["candidates"] for row in r.GENERATED.values()), 216)
        data = driver.read(path)
        self.assertEqual(r.qualified(data), ["array", "dynamic", "lifetime"])
        data["cases"][0]["linked"] = False
        with self.assertRaisesRegex(ValueError, "uncertified"):
            r.qualified(data)
        data["cases"][0]["automatic"] = False
        with self.assertRaisesRegex(ValueError, "automatic client total"):
            r.qualified(data)
        data["mode"] = "assisted"
        with self.assertRaisesRegex(ValueError, "third trial"):
            r.qualified(data)
        with patch.object(r, "transfer") as stage:
            c = object()
            plan.execute("v3-transfer", c)
            stage.assert_called_once_with(c)

    def test_all_history_inputs(self):
        self.assertEqual(plan.inventory()["pending"], [])
        r = plan.round3
        for stage in ["v3-round1-assisted", "v3-round2-assisted", "v3-transfer"]:
            self.assertLess(plan.STAGES.index(stage), plan.STAGES.index("v3-history-audit"))
        self.assertNotIn("v3-history-audit", plan.V2_STAGES)
        self.assertIn("scripts/framework_history_audit.py", driver.DRIVERS)
        self.assertIn("tests/framework_history_audit.py", driver.DRIVERS)
        counts = dict(rounds=3, callers=117, provider_claims=144, providers=9,
                      projections=432, used=425, skipped=7)
        self.assertEqual(plan.inventory()["round_three"]["audits"], counts)
        with patch.object(r, "history_clients") as stage:
            c = object()
            plan.execute("v3-history-audit", c)
            stage.assert_called_once_with(c)

    def test_second_replays(self):
        reader = plan.round2
        self.assertEqual(set(reader.RERUN.values()), {"assisted", "recheck"})
        self.assertIn("scripts/framework_transfer_repair.py", driver.DRIVERS)
        self.assertIn("transfer/round2/assisted.json", driver.DRIVERS)
        for name, mode in reader.RERUN.items():
            self.assertLess(plan.STAGES.index("v3-fresh-paired"), plan.STAGES.index(name))
            self.assertNotIn(name, plan.V2_STAGES)
            self.assertNotIn(name, history.STAGES)
            path = f"transfer/round2/{mode}-results.json"
            self.assertIn(path, driver.DRIVERS)
            self.assertEqual(driver.digest(driver.HERE / path), plan.inventory()["round_two"]["reruns"][mode])
            info = driver.read(driver.HERE / path)
            complete = 10 if mode == "recheck" else 39
            self.assertEqual(info["mode"], mode)
            self.assertEqual([info["summary"][k] for k in ("open", "complete", "automatic")],
                             [39, complete, 0])
            with patch.object(reader, "rerun", return_value="measured") as job:
                step = object()
                self.assertEqual(plan.execute(name, step), "measured")
                job.assert_called_once_with(step, mode)

    def test_current_freeze(self):
        name = "v3-snapshot"
        stages = plan.STAGES
        self.assertLess(stages.index("v2-nested"), stages.index(name))
        self.assertLess(stages.index(name), stages.index("v3-round1-recheck"))
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            log = root / "checked"
            step = SimpleNamespace(src=driver.HERE, call=lambda *args: log)
            log.write_text("Matched the source, proof registry, public verifier and comparison protocol\n")
            self.assertEqual(plan.execute(name, step), dict(snapshot=plan.inventory()["snapshot_v3"]))
            log.write_text("")
            with self.assertRaisesRegex(ValueError, "missing v3"):
                plan.execute(name, step)
            step.src = root
            (root / "verification").mkdir()
            (root / "verification/framework-v3.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "changed v3"):
                plan.execute(name, step)

    def test_fresh_pairs(self):
        name = "v3-fresh-paired"
        self.assertIn(name, plan.STAGES)
        self.assertNotIn(name, plan.V2_STAGES)
        self.assertNotIn(name, history.STAGES)
        self.assertIn("scripts/framework_paired_clients.py", driver.DRIVERS)
        self.assertIn("transfer/round2/assist.py", driver.DRIVERS)
        for path in ("paired/pricing.hpp", "paired/spec.md", "array/band_latch.hpp", "array/Contract.lean",
                     "lifetime/deposit.hpp", "lifetime/Contract.lean"):
            self.assertIn(f"transfer/round2/{path}", driver.DRIVERS)
        totals = plan.inventory()["round_two"]["fresh_paired"]
        self.assertEqual([totals[k] for k in ("clients", "early", "native", "modules", "controls")],
                         [9, 6, 36, 80, 9])
        with patch.object(plan.round2, "fresh_paired") as job:
            step = object()
            plan.execute(name, step)
            job.assert_called_once_with(step)

    def test_nested_stages(self):
        self.assertIn("v2-nested", plan.V2_STAGES)
        self.assertNotIn("v3-nested", plan.V2_STAGES)
        self.assertLess(plan.STAGES.index("v2-transfer"), plan.STAGES.index("v2-nested"))
        self.assertLess(plan.STAGES.index("v2-nested"), plan.STAGES.index("v3-nested"))
        for name, repaired in (("v2-nested", False), ("v3-nested", True)):
            with patch.object(plan.round2, "nested") as nested:
                step = object()
                plan.execute(name, step)
                nested.assert_called_once_with(step, repaired)

    def test_historical_jobs(self):
        self.assertEqual([k for k in plan.STAGES if k in history.STAGES], list(history.STAGES))
        self.assertEqual(plan.inventory()["historical"]["revision"], history.REVISION)
        v2 = plan.inventory()["historical_v2"]
        self.assertEqual((v2["revision"], v2["tree"]), (plan.REVISION_V2, plan.TREE_V2))
        self.assertEqual([k for k in plan.STAGES if k in plan.V2_STAGES], v2["stages"])
        self.assertFalse(set(plan.V2_STAGES) & set(history.STAGES))
        self.assertLess(plan.STAGES.index("v1-controls"), plan.STAGES.index("v2-build"))
        self.assertLess(plan.STAGES.index("v2-build"), plan.STAGES.index("v2-recheck"))
        with TemporaryDirectory() as temp:
            work = Path(temp)
            done = {}
            for name in ("launch", "current", "v1", "v2"):
                (work / name).mkdir()
                stage = name + "-build"
                step = driver.Step(work, dict(stage=stage, path=stage, commands=[]), done, False)
                with patch.object(plan, "build") as build:
                    plan.execute(stage, step)
                    build.assert_called_once_with(step, work / name)
                log = step.call(sys.executable, "-I", "-c", "import os; print(os.environ.get('THESEUS'))")
                self.assertEqual(log.read_text().strip(), "None")
                done[stage] = step.out
            for stage in (*history.STAGES[1:], *plan.V2_STAGES[1:], "ordinary"):
                record = dict(stage=stage, path=stage, commands=[])
                name = "v1" if stage in history.STAGES else "current" if stage == "ordinary" else "v2"
                step = driver.Step(work, record, done, False)
                log = step.call(sys.executable, "-I", "-c", "import os; print(os.environ['THESEUS'])")
                self.assertEqual(step.src, work / name)
                self.assertEqual(log.read_text().strip(), str(work / (name + "-build") / "theseus"))
                cmd = record["commands"][0]
                with patch.object(driver.subprocess, "Popen", side_effect=AssertionError("reran command")):
                    self.assertEqual(driver.Step(work, record, done, True).call(*cmd["argv"]), log)
                    for bad in (dict(code=False), dict(cwd=str(work / "launch")),
                                dict(settings=dict(cmd["settings"], THESEUS="other"))):
                        record["commands"][0] = dict(cmd, **bad)
                        with self.assertRaisesRegex(ValueError, "failed or changed command"):
                            driver.Step(work, record, done, True).call(*cmd["argv"])

    def test_historical_counts(self):
        published = Path(history.ROUND) / "initial-results.json"
        self.assertEqual(plan.digest(published), history.PUBLISHED)
        records = []
        roles = dict(Library="header", Program="program", Caller="client", Wrong="control", Link="link",
                     Safety="safety", Witness="witness")
        for case in history.read(published)["cases"]:
            for mod, status in case["groups"].items():
                role = roles.get(mod, "body" if mod.endswith("Body") else "contract")
                records.append(dict(case=case["id"], module=mod, role=role, status=status,
                                    complete_case=False, automatic=False))
        summary = dict(round="v1-initial", mode="first", planned=39, complete=0, groups=369,
                       automatic_clients=0, automatic_bodies=0, outcomes=history.OUTCOMES,
                       roles=history.ROLES, records=records)
        self.assertEqual(history.totals(summary)["outcomes"]["blocked"], 78)
        for bad in ({"complete": False}, {"mode": "assisted"}, {"records": records[:-1]},
                    {"records": [records[1], *records[1:]]},
                    {"records": [dict(records[0], automatic=0), *records[1:]]}):
            with self.assertRaises(ValueError):
                history.totals(dict(summary, **bad))

    def test_historical_rejection(self):
        # The rejected proof must fail at the exact checked stage and command.
        with (TemporaryDirectory() as temp,
              patch.object(driver.subprocess, "Popen", side_effect=AssertionError("executed log"))):
            work = Path(temp)
            base = work / "Case/Wrong"
            archive = work / "archive/sources/Case"
            for folder in (base, archive):
                folder.mkdir(parents=True)
                (folder / "Wrong.lean").write_text("example : False := by skip")
            group = dict(role="control", input="sources/Case/Wrong.lean", expect=["0 = 1"])
            log = base / "proof.log"
            log.write_text("error: unsolved goals\n⊢ 0 = 1\n")
            (base / "proof.rss").write_text("123\n")
            stage, command, _ = next(history.E.commands("Wrong", group))
            row = dict(stage=stage, command=command, returncode=1, timeout=False, wall_s=1.0,
                       peak_kib=123, self_seconds={}, log=plan.digest(log))

            def inspect(payload):
                (base / "stages.json").write_text(json.dumps([payload]))
                jobs = history.replay_groups(work, {"id": "Case"}, {"Wrong": group}, Path.cwd())
                return jobs["Wrong"]["status"]

            self.assertEqual(inspect(row), "matched control")
            for bad in ({"command": ["untrusted"]}, {"returncode": 2}, {"returncode": True},
                        {"timeout": True}, {"log": "changed"}):
                with self.assertRaises(ValueError):
                    inspect(dict(row, **bad))

    def test_v2_recheck(self):
        with TemporaryDirectory() as temp:
            work = Path(temp)
            done = {"v2-build": work / "v2-build", "v1-transfer": work / "first"}
            (work / "check").mkdir()
            step = driver.Step(work, dict(stage="v2-recheck", path="check", commands=[]), done, True)
            snapshot = step.src / round1.SNAPSHOT
            snapshot.parent.mkdir(parents=True)
            snapshot.write_text("second")
            log = work / "checked"
            log.write_text("Matched the source, proof registry, public verifier and comparison protocol\n")
            with (patch.object(round1, "PROJECT", step.src),
                  patch.object(step, "call", return_value=log),
                  patch.object(history, "engine", side_effect=StopIteration) as engine,
                  self.assertRaises(StopIteration)):
                plan.execute("v2-recheck", step)
            engine.assert_called_once_with(step.src, work / "v2-build/theseus")

    def test_round_one_copies(self):
        self.assertIn(round1.SNAPSHOT, driver.DRIVERS)
        self.assertLess(plan.STAGES.index("v1-controls"), plan.STAGES.index("v2-recheck"))
        self.assertLess(plan.STAGES.index("v2-recheck"), plan.STAGES.index("v2-assisted"))
        self.assertFalse(set(round1.STAGES) & set(history.STAGES))
        with TemporaryDirectory() as temp:
            old, new = Path(temp) / "original", Path(temp) / "assisted"
            for name in ("first", "attempt", "frozen"):
                (old / name).mkdir(parents=True)
                (old / name / "example").write_text(name)
            round1.inherit(old, new, True)
            round1.inherit(old, new, False)
            target = new / "first/example"
            target.write_text("edited")
            self.assertEqual((old / "first/example").read_text(), "first")
            with self.assertRaises(ValueError):
                round1.inherit(old, new, False)
            target.unlink()
            target.symlink_to(old / "first/example")
            with self.assertRaisesRegex(ValueError, "linked evidence"):
                round1.inherit(old, new, False)

    def test_current_round_one(self):
        self.assertEqual(plan.inventory()["round_one"]["current"], list(round1.CURRENT_STAGES))
        self.assertEqual(round1.CURRENT_STAGES, ("v3-round1-recheck", "v3-round1-assisted"))
        self.assertFalse(set(round1.CURRENT_STAGES) & set(plan.V2_STAGES))
        self.assertLess(plan.STAGES.index("v2-assisted"), plan.STAGES.index("v3-round1-recheck"))
        with (TemporaryDirectory() as temp,
              patch.object(driver.subprocess, "Popen", side_effect=AssertionError("ran a process"))):
            work = Path(temp)
            done = {s: work / s for s in ("current-build", "v1-transfer", "v2-recheck", "v2-assisted")}
            old = done["v1-transfer"]
            origin = done["v2-assisted"]
            prior = origin / "assisted"
            for f in (old / "first", prior, origin / "assisted-plan"):
                f.mkdir(parents=True)
                driver.write(f / "summary.json", {})
            driver.write(old / "first/inputs.json", {})
            data = dict(previous=round1.receipt(old / "first"), groups={})
            driver.write(prior / "inputs.json", dict(attempt=data))
            driver.write(origin / "assisted-plan/attempt.json", data)
            for name in round1.CURRENT_STAGES:
                out = work / name
                (out / "recheck/archive").mkdir(parents=True)
                c = driver.Step(work, dict(stage=name, path=name, commands=[]), done, True)
                self.assertEqual(c.src, work / "current")
                initial = name == "v3-round1-recheck"
                args = (old / "attempt", out / "recheck", "--recheck", old / "first") if initial else (
                    origin / "assisted-plan", out / "recheck", "--recheck", prior, "--complete")
                if not initial:
                    driver.write(out / "recheck/inputs.json", dict(attempt=data, recheck=round1.receipt(prior)))
                    shutil.copytree(origin / "assisted-plan", out / "recheck/archive", dirs_exist_ok=True)
                with (patch.object(c, "call") as call, patch.object(history, "engine", return_value={}),
                      patch.object(round1, "verify_recheck", side_effect=StopIteration) as first,
                      patch.object(history, "evaluate", side_effect=StopIteration) as assisted,
                      self.assertRaises(StopIteration)):
                    plan.execute(name, c)
                self.assertEqual([a.args for a in call.call_args_list],
                                 [(*round1.PYTHON, round1.METER, op, *args) for op in ("run", "check")])
                cli = done["current-build"] / "theseus"
                if initial:
                    first.assert_called_once_with(out / "recheck", old, c.src, cli, {})
                    continue
                assisted.assert_called_once_with(out / "recheck", c.src, cli)
                for file, reason in ((out / "recheck/archive/attempt.json", "assisted proof bytes"),
                                     (prior / "summary.json", "assisted receipt"),
                                     (old / "first/summary.json", "original receipt")):
                    saved = file.read_bytes()
                    file.write_text("changed")
                    with patch.object(c, "call"), self.assertRaisesRegex(ValueError, reason):
                        plan.execute(name, c)
                    file.write_bytes(saved)

    def test_round_one_recheck(self):
        # Model the selected v1 groups. Keep every blocked link, control,
        # provider goal and unused-binder error at its designated case.
        with (TemporaryDirectory() as temp,
              patch.object(driver.subprocess, "Popen", side_effect=AssertionError("ran a process"))):
            old, folder = Path(temp) / "old", Path(temp) / "current"
            for base in (old / "attempt", folder / "archive", old / "first"):
                base.mkdir(parents=True)
                (base / "summary.json").write_text("{}")
            groups, records = {}, []
            roles = dict(Library="header", Program="program", Caller="client", Wrong="control",
                         Link="link", Safety="safety", Witness="witness")
            for c in history.read(Path(history.ROUND) / "initial-results.json")["cases"]:
                key = c["id"]
                bodies = sorted(m for m in c["groups"] if m.endswith("Body"))
                groups[key] = dict(Link=dict(imports=["Caller", *bodies]), Safety=dict(imports=["Link"]))
                for mod in c["groups"]:
                    role = roles.get(mod, "body" if mod.endswith("Body") else "contract")
                    row = dict(case=key, module=mod, role=role, status="pass", automatic=False,
                               complete_case=False, residuals=0)
                    log = folder / key / mod / "proof.log"
                    log.parent.mkdir(parents=True)
                    if role == "body":
                        name = mod.removesuffix("Body")
                        put, get = {"Lag": ("sample", "ready"), "Record": ("offer", "prior"),
                                    "Ticket": ("exchange", "vacant")}[name]
                        log.write_text(f"""error: unsolved goals
case view
⊢ Class.Realization {name}.shape
case cleanup
⊢ WithInt p (Class.table ?view✝)
case initial
⊢ Class.DefaultCtor p ?view✝
case update
⊢ Class.IntCall p ?view✝ {name}.{put}
case inspect
⊢ Class.Query p ?view✝ {name}.{get}
""")
                        row.update(status="unresolved obligation", stage="proof", residuals=5)
                    elif mod == "Caller" and key in round1.UNUSED:
                        log.write_text("".join(f"error: Variable name `{p}` is not explicitly referenced.\n"
                                               for p in round1.UNUSED[key]))
                        row.update(status="unclassified failure", stage="proof")
                    elif mod == "Wrong":
                        row.update(status="matched control", stage="proof", residuals=1)
                    elif mod == "Link":
                        row.update(status="blocked", blocked=(["Caller"] if key in round1.UNUSED else []) + bodies)
                    elif mod == "Safety":
                        row.update(status="blocked", blocked=["Link"])
                    records.append(row)
            report = dict(round="v1-initial", mode="recheck", planned=39, complete=0,
                          groups=369, automatic_bodies=0, automatic_clients=0, roles=history.ROLES,
                          outcomes=round1.RECHECK, records=records)
            data = dict(attempt=dict(groups=groups))
            driver.write(old / "first/inputs.json", data)
            driver.write(folder / "inputs.json", dict(data, recheck=round1.receipt(old / "first")))

            def verify():
                return round1.verify_recheck(folder, old, Path.cwd(), None, {})

            with patch.object(history, "evaluate", return_value=report):
                self.assertEqual(verify()["groups"], 369)
                self.assertEqual(round1.compare_current(verify(), report, "recheck")["complete"], 0)
                for role, key, bad in (("link", "blocked", []), ("body", "residuals", 4),
                                       ("client", "automatic", True), ("control", "stage", "kernel")):
                    row = next(r for r in records if r["role"] == role)
                    original = row[key]
                    row[key] = bad
                    with self.assertRaises(ValueError):
                        verify()
                    row[key] = original
                provider = folder / "LagA/LagBody/proof.log"
                saved = provider.read_text()
                provider.write_text(saved.replace("Lag.sample", "Lag.ready"))
                with self.assertRaisesRegex(ValueError, "open provider obligations"):
                    verify()
                provider.write_text(saved)
                (old / "first/summary.json").write_text("stale")
                with self.assertRaisesRegex(ValueError, "original receipt"):
                    verify()

    def test_assistance_archive(self):
        data = history.read(history.PROJECT / round1.ASSISTANCE_REPORT)
        data["assisted"]["cases"][0]["seconds"] += 1
        round1.compare_assistance(data)
        for key in ("authored", "proof_inputs", "case"):
            copy = deepcopy(data)
            if key == "authored":
                copy["assisted"]["authored"]["expanded"]["client"]["tokens"] -= 1
            elif key == "proof_inputs":
                copy["proof_inputs"] = "changed"
            else:
                copy["assisted"]["cases"][0]["outcomes"]["Link"] = "blocked"
            with self.assertRaisesRegex(ValueError, key):
                round1.compare_assistance(copy)

    def test_round_one_assisted(self):
        roles = dict(history.ROLES, helper=537)
        records = [dict(case=f"Example{i % 39}", module=f"{role}{i}", role=role,
                        automatic=False, complete_case=True,
                        status="matched control" if role == "control" else "pass")
                   for role, count in roles.items() for i in range(count)]
        report = dict(round="v1-initial", mode="assisted", planned=39, complete=39, groups=906,
                      automatic_bodies=0, automatic_clients=0, roles=roles,
                      outcomes=round1.ASSISTED, records=records)
        self.assertEqual(round1.validate_totals(report, "assisted")["groups"], 906)
        again = deepcopy(dict(report, mode="recheck"))
        again["records"][0].update(wall_s=1, peak_kib=24, ledger="new", profile_units=17)
        self.assertEqual(round1.compare_current(again, report, "assisted")["complete"], 39)
        for bad in (dict(automatic_clients=39), dict(mode="assisted"), dict(records=again["records"][:-1])):
            with self.assertRaises(ValueError):
                round1.compare_current(dict(again, **bad), report, "assisted")
        for bad in (dict(stage="audit"), dict(automatic=True), dict(level="contract"),
                    dict(status="matched control"), dict(residuals=1)):
            altered = [dict(again["records"][0], **bad), *again["records"][1:]]
            with self.assertRaisesRegex(ValueError, "round-one outcomes"):
                round1.compare_current(dict(again, records=altered), report, "assisted")
        for bad in ({"automatic_clients": True}, {"automatic_bodies": 48}, {"mode": "first"},
                    {"complete": 0}, {"roles": dict(roles, helper=536)}, {"records": records[:-1]}):
            with self.assertRaises(ValueError):
                round1.validate_totals(dict(report, **bad), "assisted")
        with TemporaryDirectory() as temp:
            root = Path(temp)
            test_log = root / "checks.log"
            test_log.write_text("Ran 5 tests in 1.0s\n\nOK\n")
            def record(*args):
                commands.append(args[2:])
                return test_log
            commands = []
            c = SimpleNamespace(done={"v2-build": root / "v2-build", "v1-transfer": root / "original"},
                                src=root, out=root, replay=True, call=record)
            with (patch.object(round1, "inherit", side_effect=AssertionError("unexpected copy")),
                  patch.object(round1, "verify_assisted", side_effect=StopIteration) as verify,
                  self.assertRaises(StopIteration)):
                round1.assisted(c)
            verify.assert_called_once_with(root, root / "original", c.src, root / "v2-build/theseus")
            self.assertEqual([c[0] for c in commands], [
                "transfer/round1/test_assessed.py", "transfer/round1/assist.py",
                round1.METER, round1.METER, "transfer/round1/assessed.py", "transfer/round1/assessed.py"])
            self.assertEqual([(c[1], c[-1]) for c in commands[2:4]],
                             [("run", "--complete"), ("check", "--complete")])
            self.assertEqual(commands[-1][-1], "--check")

    def test_inventory(self):
        self.assertIn("evaluation-controls", plan.STAGES)
        self.assertEqual(len(plan.STAGES), len(set(plan.STAGES)))
        self.assertEqual(len(plan.manifest(Path.cwd())), 309)
        self.assertEqual(len(list(plan.extra_imports())), 12)
        self.assertEqual(len(plan.REPLAY), 9)
        self.assertEqual(len(plan.GROUPS), 6)
        for group in plan.REPLAY:
            self.assertLess(plan.STAGES.index("replay-" + group), plan.STAGES.index("aggregate"))
        for group in plan.GROUPS:
            self.assertLess(plan.STAGES.index("fresh-replay-" + group), plan.STAGES.index("fresh-aggregate"))

    def test_mixed_calls_and_series(self):
        early = "namespace Campaign\ntheorem client : Claim := by cpp_client\n"
        extra = "theorem folded : Claim := by cpp_series storage start push test\n"
        ordinary, dual = early + "end Campaign", early + extra + "end Campaign"
        plan.check_invocation(ordinary, False)
        plan.check_invocation(dual, True)
        for bad in (ordinary, dual.replace("folded : Claim", "folded : True"),
                    dual.replace("cpp_client", "exact answer"), dual.replace("push test", "push"),
                    dual.replace("cpp_series", "cpp_client"), dual.replace("cpp_client", "simp cpp_client")):
            with self.assertRaisesRegex(ValueError, "invocation"):
                plan.check_invocation(bad, True)
        with self.assertRaisesRegex(ValueError, "invocation"):
            plan.check_invocation(dual, False)

    def test_vc_denominators(self):
        # Keep the same total in every corrupt record.
        vc = plan.conditions
        records = {m: [] for m in ("Clearing", "SlotUpdate", "Releasing")}
        for mod, prefix, rule, jobs in vc.EXPECTED:
            for suffix, kind, closed in jobs:
                records[mod].append(dict(attempt=prefix+"."+suffix, rule="Theseus.Framework.VC."+rule,
                                         closed=closed, **{"class": kind}))

        def check(commands):
            totals = vc.totals({k: "\n".join(map(json.dumps, v)) for k, v in commands.items()})
            self.assertEqual(totals, {"footprint": [3, 6], "cost": [3, 4], "guard": [0, 1],
                                      "exit": [0, 1], "body": [0, 1], **{k: [1, 1] for k in
                                      ("initiation", "normal", "events", "transition", "progress", "preservation")}})
        check(records)
        for key, bad in (("closed", 1), ("closed", False), ("rule", "loop"), ("class", "cost"),
                         ("attempt", records["Clearing"][0]["attempt"])):
            changed = deepcopy(records)
            changed["Clearing"][1][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(changed)
        changed = deepcopy(records)
        changed["Releasing"].append(changed["Clearing"].pop())
        with self.assertRaises(ValueError):
            check(changed)

    def test_disposal_inventory(self):
        self.assertTrue(set(plan.DISPOSAL_READERS) <= set(driver.DRIVERS))
        proof = plan.disposal_reader()
        self.assertEqual(list(proof.OWNERSHIP_CONTROLS), ["MissingOwner", "OmittedRelease"])
        self.assertEqual(proof.audit().count("#print axioms "), 8)
        for name in proof.OWNERSHIP_CONTROLS:
            with self.assertRaisesRegex(ValueError, "unexpected " + name):
                proof.check_control(name, "error: Tactic `assumption` failed")

    def test_renewal_frame(self):
        cell = "cell γ a (b.generation + 1)"
        owner = " ∗ owner γ a.block Storage.auto Ty.int 1"
        for name, before, after in (("LostOwner", 1, 0), ("WithoutOwner", 0, 1), ("Duplicate", 1, 2)):
            row = dict(id="renew.restore", span=dict(first="case.cpp:5:3"), resources="slot",
                       assumptions=["binding"], goal=f"{cell}{owner * before} ⊢ {cell}{owner * after}")
            row["class"] = "footprint"
            text = json.dumps(dict(obligations=[row], schema=1, remaining=1)) + "\nerror: unsolved goals"
            plan.renewal_rejection(name, text)
            for changed in (text.replace("owner", "cell"), text.replace("restore", "take"),
                            text.replace("unsolved goals", "unknown identifier")):
                with self.assertRaises(ValueError):
                    plan.renewal_rejection(name, changed)

    def test_extension_inventory(self):
        groups = plan.EXTENSIONS
        entries = [e for rows in groups.values() for e in rows]
        self.assertEqual(len({e["seed"] for e in entries}), 31)
        self.assertFalse(set(str(e["seed"]) for e in entries)
                         & ({e["replay"].split(":")[0] for e in entries} | set(plan.SEEDS) | {str(plan.FRESH)}))
        self.assertEqual([k for k in plan.STAGES if k.startswith("extension-")],
                         ["extension-" + k for k in groups])
        self.assertEqual(set(groups), set(plan.EXTENSION_TOTALS))
        self.assertEqual([sum(xs) for xs in zip(*plan.EXTENSION_TOTALS.values())], [102, 392, 529, 102])
        for group, rows in groups.items():
            counts = [0]*4
            for item in rows:
                if item["script"] == ["while_vcs"]:
                    self.assertEqual(item["variants"], ["cursor", "clear"])
                    self.assertEqual(len(item["modules"]), 10)
                    self.assertEqual(item["reject"], ["MissingRank", "ReplayRank"])
                    for j, n in enumerate([4, 16, 2*item["reports"], 2*len(item["reject"])]):
                        counts[j] += n
                    continue
                names = set()
                for i in range(2):
                    for v in item["variants"]:
                        path, _, mods, reject, audits = plan.variant_plan(item, i, v)
                        self.assertNotIn(path, names)
                        names.add(path)
                        self.assertFalse(set(mods) & set(reject))
                        counts[0] += 1
                        counts[1] += 0 if v in ("moved", "increment") else 4
                        counts[2] += audits
                        counts[3] += 2 if v == "moved" else len(reject)
            self.assertEqual(counts, plan.EXTENSION_TOTALS[group])
        compile(plan.SLOT_RUN, "slot", "exec")

    def test_range_directories(self):
        # File names follow fuzz/range_proofs.py and fuzz/range_clients.py.
        for group, script, names in [
                ("conditions", "range_proofs", "000-paint 000-reverse 001-paint 001-reverse"),
                ("collections", "range_clients", "000-paint 001-reverse 002-paint 003-reverse")]:
            with self.subTest(script=script):
                entry, = [e for e in plan.EXTENSIONS[group] if e["script"] == [script]]
                paths = [plan.variant_plan(entry, i, kind)[0]
                         for i in range(2) for kind in entry["variants"]]
                self.assertEqual(paths, [name + "/result.json" for name in names.split()])

    def test_extension_controller(self):
        # Synthetic two-point batch. No generator, compiler or kernel invocation.
        entry = deepcopy(next(e for e in plan.EXTENSIONS["owners"]
                              if e["script"][1:] == ["--variant", "gated"]))
        entry["seed"] = 11
        with TemporaryDirectory() as temp:
            out = Path(temp)
            work = out / "tmp/campaign"
            work.mkdir(parents=True)
            for folder in (out, work):
                (folder / "theseus").write_bytes(b"synthetic")
            kernel = ["replaying " + m for m in entry["modules"]]
            draws = [[0, 1, 2], [1, 2, 3]]

            def call(*args, **env):
                target = out / "command.log"
                if args[0].startswith("fuzz/target/"):
                    self.assertEqual(args[1:], ("draw", "unique"))
                    self.assertEqual(env, dict(EPHYRA_REPLAY=entry["replay"], EPHYRA_SEED=11, EPHYRA_TESTS=1))
                    target.write_text("".join(" ".join(map(str, line))+"\n" for line in draws))
                elif args[0] == "leanchecker":
                    self.assertEqual(set(args[2:]), set(entry["modules"]))
                    target.write_text("\n".join(kernel))
                else:
                    self.assertEqual(list(args), plan.PY + ["fuzz/automatic_owner.py", "--variant", "gated"])
                    target.write_text(str(work)+"\n")
                return target

            c = SimpleNamespace(out=out, call=call, done={"current-build": out})
            cases = [["replay", entry["replay"], 0], ["draw", "11:0", 1]]
            (work / "inputs.json").write_text(json.dumps(dict(cases=cases)))
            (work / "summary.json").write_text(json.dumps(dict(total=2, failures=[])))
            for _, point, i in cases:
                path, status, mods, reject, n = plan.variant_plan(entry, i, "gated")
                folder = (work / path).parent
                folder.mkdir()
                case = dict(zip(["shape", "n", "k"], draws[i]))
                record = dict(case=dict(family="unique", **case), variant="gated", stage=status,
                              point=point, spec=dict(allowed=[1]), native=[1]*4, fixed="ok 1\n",
                              search="complete\nok 1\n", diagnostics="", search_status=0,
                              coalesced=False, controls=["refutation", "wrong caller"])
                (work / path).write_text(json.dumps(record))
                (folder / "case.cpp").write_text("int main() { return 1; }")
                for mod in mods + reject:
                    m = n if mod == "Checks" else 0
                    src = "".join(f"#print axioms v{j}\n" for j in range(m))
                    log = "".join(f"'Campaign.v{j}' depends on axioms: [propext]\n" for j in range(m))
                    if mod == "Open":
                        src = "theorem client : True := by cpp_client\nend Campaign"
                    if mod == "Program":
                        src = plan.digest(folder / "case.cpp")
                    if mod in reject:
                        log = "case.cpp:2:1: error: unsolved goals"
                    else:
                        (folder / (mod + ".olean")).write_bytes(b"synthetic" * 32)
                    (folder / (mod + ".lean")).write_text(src)
                    (folder / (mod + ".log")).write_text(log)
            def check():
                return plan.extension_batch(c, entry, "synthetic")

            self.assertEqual(check()["reports"], 10)
            for key, bad in (("native", [1]*3), ("point", "11:1"), ("search_status", 6),
                             ("stage", "Open"), ("controls", []), ("variant", "other")):
                (work / path).write_text(json.dumps(dict(record, **{key: bad})))
                with self.assertRaises(ValueError, msg=key):
                    check()
            (work / path).write_text(json.dumps(record))
            for p, substitute in ((folder / "Wrong.log", ""), (folder / "Checks.log", ""),
                                  (folder / "case.cpp", "int main() { return 0; }"),
                                  (folder / "Open.lean", "theorem client : True := by trivial"),
                                  (work / "summary.json", '{"total":1,"failures":[]}')):
                previous = p.read_text()
                p.write_text(substitute)
                with self.assertRaises(ValueError):
                    check()
                p.write_text(previous)
            draws[1][0] += 1
            with self.assertRaisesRegex(ValueError, "input mismatch"):
                check()
            draws[1][0] -= 1
            kernel.pop()
            with self.assertRaisesRegex(ValueError, "kernel inventory"):
                check()

    def test_extension_d1(self):
        def command(text):
            return dict(status=0, stdout=text, stderr="")

        digest = "83da0dc8f15733890f48135f6b8ac1a410e5871a2658f6198339860f47cd7e3a"
        row = dict(spec=dict(allowed=[153, 172]), digest=digest, complete=True,
                   commands=dict(fixed=command("ok 153\n"), all=command("complete\nok 153\nok 172\n"),
                                 native=command("188\n188\n153\n153\n")),
                   native=[188, 188, 153, 153], outside=[[0, 188], [1, 188]])
        with patch.object(plan, "digest", return_value=digest):
            for point, changed in (("427007:1", dict(row, outside=[])), ("427007:0", row),
                                   ("427007:1", dict(row, digest="changed"))):
                with self.assertRaises(ValueError):
                    plan.extension_observations("argument_orders", changed, Path.cwd(), point)
            self.assertEqual(plan.extension_observations("argument_orders", row, Path.cwd(), "427007:1"),
                             "D1 mismatch")

        # 84026004:0 minimized to the earlier D1 boundary. It still fails the
        # native gate. The reporting exception applies only to the pinned replay.
        fresh = "f796a9e87d4f385972aee2acaccf287c1f4ef18ce52bc926da47b44e94b32287"
        observed = dict(spec=dict(allowed=[107, 208]), digest=fresh, complete=True,
                        commands=dict(fixed=command("ok 107\n"), all=command("complete\nok 107\nok 208\n"),
                                      native=command("210\n210\n107\n107\n")),
                        native=[210, 210, 107, 107], outside=[[0, 210], [1, 210]])
        with patch.object(plan, "digest", return_value=fresh):
            with self.assertRaisesRegex(ValueError, "unclassified native discrepancy"):
                plan.extension_observations("argument_orders", observed, Path.cwd(), "84026004:0")

    def test_moved_site_records(self):
        entry = next(e for e in plan.EXTENSIONS["sources"] if e["script"] == ["slot_sites"])
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            target = folder / "good"
            for name in entry["modules"]:
                binary = target / (name.replace(".", "/") + ".olean")
                binary.parent.mkdir(parents=True, exist_ok=True)
                binary.write_bytes(b"synthetic")
            (target / "Inspect.lean").write_text("#print axioms linked\n#print axioms allMethods\n")
            draw = [1, 1, 1, 1, 1]
            (folder / "input.json").write_text(json.dumps(draw))
            output = "".join("replaying " + name + "\n" for name in entry["modules"])
            proof = "".join(f"'Probe.{key}' depends on axioms: [propext]\n" for key in ("linked", "allMethods"))
            rows = [("Inspect", 0, proof), ("kernel", 0, output),
                    ("Slots/Selected", 1, "Source.size"), ("Slots/Selected", 1, "missing expression")]

            def save(events):
                (folder / "events.jsonl").write_text("".join(
                    json.dumps([name, dict(status=status, stdout=text, stderr="")]) + "\n"
                    for name, status, text in events))

            save(rows)
            plan.check_slot(folder, draw, entry)
            for i in range(len(rows)):
                save(rows[:i] + rows[i+1:])
                with self.assertRaises(ValueError):
                    plan.check_slot(folder, draw, entry)

    def test_evaluator_totals(self):
        roles = dict(Library="header", Program="program", Proof="body", Caller="client",
                     Link="link", Safety="safety", Witness="witness", Wrong="control")
        rows = [dict(case="Sample", module=k, role=v, complete_case=True,
                     status="matched control" if k == "Wrong" else "pass",
                     automatic=k in ("Proof", "Caller")) for k, v in roles.items()]
        first = dict(round="development", mode="first", planned=1, complete=1, groups=8,
                     roles=dict.fromkeys(roles.values(), 1), automatic_bodies=1, automatic_clients=1,
                     outcomes={"matched control": 1, "pass": 7}, records=rows)
        self.assertEqual(plan.evaluation_claims("first", first)["complete"], 1)
        for key, bad in (("planned", True), ("automatic_clients", 2), ("complete", 0),
                         ("records", rows[:-1]), ("records", rows[:-1] + rows[:1])):
            with self.assertRaises(ValueError, msg=key):
                plan.evaluation_claims("first", dict(first, **{key: bad}))
        retry = deepcopy(first)
        retry.update(mode="recheck", automatic_clients=0, automatic_bodies=0)
        with self.assertRaises(ValueError):
            plan.evaluation_claims("recheck", retry)
        for row in retry["records"]:
            row["automatic"] = False
        self.assertEqual(plan.evaluation_claims("recheck", retry)["automatic_clients"], 0)
        failures = dict(Proof="unresolved obligation", Witness="failed audit", Link="blocked", Safety="blocked")
        retry.update(mode="assisted", complete=0, outcomes={"matched control": 1, "pass": 3, "blocked": 2,
                                                          "unresolved obligation": 1, "failed audit": 1})
        for row in retry["records"]:
            row.update(complete_case=False, status=failures.get(row["module"], row["status"]))
        self.assertEqual(plan.evaluation_claims("negative", retry)["complete"], 0)
        rows = {r["module"]: r for r in retry["records"]}
        rows["Proof"]["status"], rows["Witness"]["status"] = "failed audit", "unresolved obligation"
        with self.assertRaises(ValueError):
            plan.evaluation_claims("negative", retry)

    def test_evaluator_class_replay(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            log = root / "checked.log"
            cases = ["IntList", "Unique"]
            log.write_text("".join(f"Checked native import, contract, open client and replay for {c}\n"
                                   for c in cases))
            groups = dict(Library=dict(role="header"), Program=dict(role="program"),
                          Contract=dict(role="contract"), Caller=dict(role="client", level="contract",
                          judgment="complete", closure=["Contract", "Program"]))
            data = dict(cases=[dict(id=c) for c in cases], groups=dict.fromkeys(cases, groups))
            (root / "inputs.json").write_text(json.dumps(data))
            for case in cases:
                for mod in groups:
                    target = root / case / mod
                    target.mkdir(parents=True)
                    native = mod in ("Library", "Program")
                    stages = (["import", "freshness-import", "translation", "kernel"] if native else
                              ["proof", "audit", "kernel"])
                    for artifact in (mod + ".olean", mod + ".lean" if native else "Inspect.olean"):
                        (target / artifact).write_bytes(b"fixture")
                    rows = []
                    for tag in stages:
                        sample = target / (tag + ".log")
                        sample.write_bytes(b"fixture")
                        rows.append(dict(stage=tag, timeout=False, returncode=0,
                                         log=plan.digest(sample), artifact=plan.digest(sample)))
                    targets = [mod] if native else [mod, "Inspect"]
                    rows[-1]["command"] = ["/usr/bin/env", "-C", "{out}", "leanchecker", *targets]
                    record = target / "stages.json"
                    record.write_text(json.dumps(rows))
            self.assertEqual(plan.evaluation_classes(root, log)["kernel_replays"], 8)
            for bad in (rows[:-1], rows[:-1] + [dict(rows[-1], returncode=1)],
                        rows[:-1] + [dict(rows[-1], command=rows[-1]["command"][:-1])]):
                record.write_text(json.dumps(bad))
                with self.assertRaises(ValueError):
                    plan.evaluation_classes(root, log)
            record.write_text(json.dumps(rows))
            (target / "Caller.olean").write_bytes(b"changed")
            with self.assertRaises(ValueError):
                plan.evaluation_classes(root, log)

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

    def test_external_user_path(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            path = None

            def call(*args, **opts):
                nonlocal path
                log = root / "stage"
                if args == ("lean", "--print-prefix"):
                    log.write_text(str(root))
                elif args == ("lake", "env", "printenv", "LEAN_PATH"):
                    path = opts["PATH"]
                    self.assertTrue(shutil.which("printenv", path=path))
                    self.assertFalse(shutil.which("python3", path=path))
                    log.write_text("dependencies")
                elif args == ("bash", "tests/framework_driver.sh"):
                    self.assertIsNotNone(path)
                    self.assertEqual(path, opts["PATH"])
                    log.write_text("External driver checked both answers, stale inputs, reports and evidence controls")
                elif args == ("bash", "examples/tutorial/check.sh", str(root)):
                    self.assertEqual(path, opts["PATH"])
                    log.write_text(
                        "Verified receipt.cpp with result 20, including link, safety, witness and dependency audit\n"
                        + "Verified checkout.cpp with result 14, including link, safety, witness and dependency audit\n"*2
                        + "Tutorial passed stale, bound and answer controls, two callers and custom framing.")
                else:
                    self.assertEqual(args, (*plan.PY, "scripts/logic_tutorial.py", "--clean"))
                return log

            tools = root / "tools"
            tools.mkdir()
            ctx = SimpleNamespace(call=call, mkdir=lambda _: tools, replay=False, src=root)
            self.assertFalse(plan.tutorial(ctx)["python_on_user_path"])
            ctx.replay = True
            self.assertFalse(plan.tutorial(ctx)["python_on_user_path"])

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

    def test_generated_provenance(self):
        with TemporaryDirectory() as temp:
            src = Path(temp)
            build, work = src / "build", src / "proofs"
            for folder in (build, work, src / "docs", src / ".git"):
                folder.mkdir()
            rev = "a" * 40
            (src / ".git/HEAD").write_text(rev + "\n")
            (src / "docs/LogicVersion.sha256").write_bytes(b"api")
            for d in (build, work):
                (d / "theseus").write_bytes(b"current")
            pin = dict(cli=plan.hash_text("current"), revision=rev, ephyra="0.0.1")
            old = dict(pin, api=plan.hash_text("api"))
            rows = [dict(versions=old), dict(versions=old)]
            self.assertEqual(plan.proof_origin(src, build, work, legacy=rows), old)
            for key in old:
                bad = [rows[0], dict(versions={**old, key: "different"})]
                with self.assertRaisesRegex(ValueError, "provenance"):
                    plan.proof_origin(src, build, work, legacy=bad)
            (work / "versions.json").write_text(json.dumps(pin))
            self.assertEqual(plan.proof_origin(src, build, work), pin)
            (work / "versions.json").write_text(json.dumps(dict(pin, revision="archive")))
            with self.assertRaisesRegex(ValueError, "provenance"):
                plan.proof_origin(src, build, work)
            (work / "theseus").write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "CLI differs"):
                plan.proof_origin(src, build, work, legacy=rows)

    def test_generated_replay_inventory(self):
        with TemporaryDirectory() as temp:
            def report(name, kind, count, modules):
                d = Path(temp).resolve() / name
                d.mkdir(exist_ok=True)
                source = d / "summary.json"
                source.write_text(json.dumps(dict(kind=kind, input=name, passed=count,
                                                  module_count=modules, complete=True)))
                return dict(path=str(d), sha256=plan.digest(source), kind=kind, input=name,
                            count=count, modules=modules)

            def check(items, total, fresh=False):
                paths = [Path(r["path"]) for r in items]
                plan.replay_reports(dict(reports=items, module_count=total), paths, fresh)

            launch = report("a", "launch", 309, 856)
            old = report("b", "framework", 309, 2144)
            new = report("c", "framework", 96, 678)
            check([launch, old], 3000)
            check([new], 678, True)
            with self.assertRaisesRegex(ValueError, "wrong generated replay report"):
                check([dict(new, sha256="different")], 678, True)
            with self.assertRaisesRegex(ValueError, "replay inventory"):
                check([new], 677, True)
            # Keeping the sum cannot substitute a missing module in one arm.
            short = report("d", "launch", 309, 855)
            long = report("e", "framework", 309, 2145)
            with self.assertRaisesRegex(ValueError, "replay inventory"):
                check([short, long], 3000)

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
            changed = deepcopy(state)
            changed["finished"] = 1
            with self.assertRaisesRegex(ValueError, "completion"):
                driver.prefix(changed, root, driver.Tree())
            changed = deepcopy(state)
            changed["attempts"][0]["result"]["count"] = True
            with self.assertRaisesRegex(ValueError, "stale result"):
                driver.prefix(changed, root, driver.Tree())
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
