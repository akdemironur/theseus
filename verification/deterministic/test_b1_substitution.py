"""Process-free fixture tests. No launch plan, build, Lean process or saved result."""
from contextlib import contextmanager
import copy
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_substitution as b


def fixtures(row):
    slots = []
    for case in b.CASES[row]:
        controls = [k.split("@")[0] for k in b.CONTROLS[row] if "@" not in k or k.endswith("@" + case)]
        for arm in b.ARMS[row]:
            slots.append(dict(slot=b.key([case, arm]), case=case, arm=arm, row=row, trial=1,
                              protocol="compare", output="first", lane="serial", controls=controls))
    return slots


@contextmanager
def policy(row):
    slots = fixtures(row)
    spec = dict(id=row, phase=8, controls=b.CONTROLS[row], charge=b.CHARGE[row],
                replay="provider client link adequacy witness".split())
    with patch.object(b.coverage, "policies", return_value=(None, dict(rows=[spec]))), \
         patch.object(b.coverage, "slots", return_value=copy.deepcopy(slots)):
        yield slots


def roots(row):
    # Fixture reports use the actual reviewed names without executing Lean.
    base = {}
    for target in b.TARGETS[row]:
        table = {}
        for _, mod, file in b.c.units(b.c.recipe(target)):
            if mod not in ("AccumulatorMethods", "AccumulatorLink", "AccumulatorClient", "AccumulatorWitness",
                           "AccumulatorResults", "OwnerInstall", "OwnerComplete", "OwnerWitness",
                           "OwnerResults", "CombinedResults", "CombinedWitness"):
                continue
            table[mod] = printed(Path(file))
        base[target] = dict(roots=table)
    extra = {}
    for tag, _, groups in b.extensions(row):
        table = {}
        for m, _, f in b.modules(groups):
            if tag in ("A", "B", "C", "mutant") or (tag == "shift" and m in ("ShiftRoutes", "ShiftResults", "StableControls")):
                table[m] = printed(f)
        extra[tag] = dict(roots=table, replay=[m for m, _, _ in b.modules(groups)])
    return base, extra


def printed(f):
    text = f.read_text()
    ns = re.search(r"^namespace (\S+)$", text, re.M)[1]
    return [ns + "." + n for n in re.findall(r"^#print axioms (\S+)", text, re.M)]


class Protocol(unittest.TestCase):
    def setUp(self):
        stopped = patch.object(subprocess, "Popen", side_effect=AssertionError("process forbidden"))
        stopped.start()
        self.addCleanup(stopped.stop)

    def test_groups(self):
        for row in (b.SUB, b.COM):
            with policy(row) as slots:
                keys = b.group(slots)
                self.assertEqual(len(set(keys)), 6)
                job = dict(keys=keys, output="synthetic")
                route = {k: dict(ordinal=i, kind="driver", command=b.key(job), wave=2, output="synthetic")
                         for i, k in enumerate(keys)}
                b.routes(slots, job, route)
                route[keys[-1]]["ordinal"] = 0
                with self.assertRaises(ValueError):
                    b.routes(slots, job, route)
                for wrong in [slots[:-1], slots[::-1], slots + slots, [dict(slots[0], controls=[]), *slots[1:]]]:
                    with self.assertRaises(ValueError):
                        b.group(wrong)

    def test_unreviewed(self):
        b.registration(b.SUB)
        b.registration(b.COM)
        with patch.object(b, "REVIEWED", {k: v for k,v in b.REVIEWED.items() if k != str(b.OVERLAY)}), \
             self.assertRaisesRegex(ValueError, "unreviewed"):
            b.registration(b.COM)
        with patch.object(b, "REVIEWED", {}):
            for row in (b.SUB, b.COM):
                with self.assertRaisesRegex(ValueError, "unreviewed"):
                    b.registration(row)

    def test_native_inputs_and_order(self):
        equal, step, refusal, stale = b.units("C")
        self.assertEqual(equal["decl"], "Pair.equalA")
        self.assertEqual(stale["decl"], "Pair.clientBA")
        self.assertEqual(equal["includes"], ["examples/deterministic", "tests/framework/pair/equal"])
        for unit in (step, refusal, equal, stale):
            available = {s: Path(s) for s in b.c.inputs(unit)}
            b.c.quoted(available, unit)
            with self.assertRaises(ValueError):
                b.c.quoted(available, dict(unit, headers=unit["headers"][::-1]))
        self.assertEqual([m["mod"] for m in b.units("mutant")], ["BadOwnerB", "BadTransferB", "BadRecoverB"])

    def test_mutant_project(self):
        files = b.overlay()
        for f, digest in [("lakefile.toml", "1f5d9a378456486ffd2eb420e6538827fb475e7a1130cebf2d264878c43bad64"),
                          ("lake-manifest.json", "96609c8e205c900e4a0f1afc3241db1fcca3d8b711adcf59fad20115dc314e9c")]:
            self.assertEqual(b.coverage.digest(files[f]), digest)
        self.assertEqual(files["lean-toolchain"], Path("lean-toolchain").read_bytes())
        self.assertEqual(files[b.OWNER], b.OVERLAY.read_bytes())

    def test_role_cuts(self):
        fake = [Path("/fixture/base")]
        placeholders = [dict(name=n, argv=["stub"], env={}) for n in
                        ("create-A", "create-B", "create-Both", "install-A", "verify-A", "install-B", "verify-B",
                         "pair-A", "pair-B", "pair-Both", "verify-Both", "tool", "install-tests")]
        with patch.object(b.c, "search_roots", return_value=fake), patch.object(b.w, "environment", return_value={}), \
             patch.object(b.w, "commands", return_value=placeholders):
            for row in (b.SUB, b.COM):
                rows = list(b.steps(Path("/synthetic"), row))
                steps = {s["name"]: s for s in rows}
                self.assertEqual(len(steps), len(rows))
                tag, mod = ("C", "EqualWitness") if row == b.SUB else ("mutant", "BadOwnerWitness")
                path = steps[tag + "-" + mod]["env"]["LEAN_PATH"]
                self.assertNotIn("proofs", path)
                self.assertNotIn("objects", path)
                self.assertNotIn("check-", path)
                self.assertNotIn("witness", steps["A-CompareAManual"]["env"]["LEAN_PATH"])
                self.assertIn("witness", steps["A-CompareAResults"]["env"]["LEAN_PATH"])
                self.assertLess(list(steps).index("verify-A"), list(steps).index("A-CompareAPrivate"))
                for u in b.units(tag):
                    first = steps[tag + "-write-" + u["mod"]]
                    second = steps[tag + "-check-" + u["mod"]]
                    self.assertEqual(first["argv"], second["argv"] + ["--write"])
                    self.assertEqual(first["argv"][3], "/synthetic/data/extra-" + tag.lower() +
                                     "/native/" + u["mod"] + ".lean")
                    self.assertEqual(second["env"]["LEAN_PATH"], "/fixture/base")
                    self.assertEqual(first["env"]["LEAN_PATH"], "/fixture/base")
                    if row == b.COM:
                        self.assertTrue(first["cwd"].endswith("/extra-mutant/overlay"))
                self.assertEqual("verify-Both" in steps, row == b.COM)

    def test_substitution_roots(self):
        base, extra = roots(b.SUB)
        slots = fixtures(b.SUB)
        proof = b.claims(slots, base, extra)
        self.assertEqual(len({n for s in proof["ordered"] for n in s["observations"]}), 12)
        self.assertEqual(proof["ordered"][0]["methods"], ["Accumulator.Client.Single.spec"])
        self.assertEqual(proof["ordered"][5]["methods"], ["Accumulator.Comparison.matched"])
        self.assertEqual(proof["ordered"][4]["links"], ["Accumulator.Comparison.stepManual",
                                                        "Accumulator.Comparison.refuseManual"])
        for mod, name in [("CompareCountdownControls", n) for n in
                          ("strongerPre", "weakerPost", "drift", "footprint", "stale")] + [
                              ("EqualWitness", "stepWitness"), ("CompareCountdownDirect", "direct"),
                              ("CompareCountdownResults", "refuseG"), ("CompareCountdownLink", "stepManual")]:
            bad = copy.deepcopy(extra)
            table = bad["C"]["roots"][mod]
            table[:] = [n for n in table if not n.endswith("." + name)]
            with self.assertRaisesRegex(ValueError, mod):
                b.claims(slots, base, bad)

    def test_composition_controls(self):
        with self.subTest(row=b.COM):
            slots = fixtures(b.COM)
            base, extra = roots(b.COM)
            for name, expected in b.MUTANT_ROOTS.items():
                self.assertEqual(extra["mutant"]["roots"][name], expected)
            proof = b.claims(slots, base, extra)
            self.assertEqual([i for i, s in enumerate(proof["ordered"]) if "proof:broken-guarantee" in s["controls"]],
                             [2, 3])
            self.assertEqual(proof["ordered"][5]["observations"], ["ShiftResults.manualAB", "ShiftResults.manualBA"])
            for tag, mod in [("shift", "ShiftResults"), ("mutant", "BadOwnerReject"), ("mutant", "BadOwnerWitness"),
                             ("B", "CompareOwnerResults")]:
                bad = copy.deepcopy(extra)
                bad[tag]["roots"][mod] = []
                with self.assertRaisesRegex(ValueError, mod):
                    b.claims(slots, base, bad)
            extra["scope"]["replay"].pop()
            with self.assertRaises(ValueError):
                b.claims(slots, base, extra)

    def test_assumptions_and_auxiliaries(self):
        src = "#print axioms proof"
        clean = "'Demo.proof' depends on axioms: [propext, Quot.sound]\n"
        self.assertEqual(b.reports("M", src, clean, set()), ["Demo.proof"])
        for s in ("", clean * 2, clean.replace("propext", "sorryAx"), clean.replace("proof", "discard")):
            with self.assertRaises(ValueError):
                b.reports("M", src, s, set())
        with self.assertRaises(ValueError):
            b.reports("CompareCountdownAudit", "", "", set())

    def test_extension_inventory(self):
        # Synthetic stream and object headers only. These are consistency
        # fixtures, never substitutes for a supervisor or kernel attestations.
        for row in (b.SUB, b.COM):
            for tag, target, groups in b.extensions(row):
                base = dict(modules={m: "proofs" for m in b.c.TOOLS})
                for n in b.c.GROUPS[target]:
                    plan = b.c.recipe(n)
                    base["modules"].update({t["mod"]: "native" for t in plan["translations"]})
                    base["modules"].update({m: "witness" if role == "witness" else "proofs"
                                            for role, m, _ in b.c.units(plan)})
                with self.subTest(tag=tag), tempfile.TemporaryDirectory(dir=HERE if not HERE.is_relative_to(b.w.ROOT) else None) as tmp:
                    folder = Path(tmp)
                    dest = folder / "data" / ("extra-" + tag.lower())
                    src = Path(".")
                    if tag == "mutant":
                        src = dest / "overlay"
                        for name, content in b.overlay().items():
                            f = src / name
                            f.parent.mkdir(parents=True, exist_ok=True)
                            f.write_bytes(content)
                        base["declarations"] = {m: b.coverage.digest(b"fixture")
                                                for m in ("B", "ClientTransferB", "ClientRecoverB")}
                    def log(mod, text):
                        b.stream(folder, tag + "-" + mod)[0].write_text(text)
                    names = []
                    def obj(mod, region):
                        names.append(mod)
                        f = dest / region / (mod + ".olean")
                        f.parent.mkdir(parents=True, exist_ok=True)
                        f.write_bytes(b"olean\x00\x004.37.1\x00fixture")
                    for unit in b.units(tag):
                        name, m = unit["decl"], unit["mod"]
                        obj(m, "native")
                        log(m, "")
                        f = dest / "native" / (m + ".lean")
                        lines = ["import Theseus.Declarations", "", "-- Generated by theseus import",
                                 "-- Clang fixture clang version 22.1.2",
                                 "-- Flags -x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors "
                                 "-ffp-contract=off -fno-color-diagnostics" + "".join(" -I" + i for i in unit["includes"]),
                                 "-- Declarations SHA256 " + b.coverage.digest(b"fixture")]
                        lines.extend(f"-- {s} SHA256 {b.digest(src / s)}" for s in b.c.inputs(unit))
                        f.write_text("\n".join(lines + [f"def {name} : Theseus.Program :=", "  fixture",
                            f"def {name}_declarations : Theseus.Declarations {name} :=", "  ⟨fixture⟩", ""]))
                        for action in ("write", "check"):
                            log(action + "-" + m, f"Checked {b.c.inputs(unit)[0]} as {name} in {f}\n")
                    for m, role, f in b.modules(groups):
                        obj(m, "witness" if role == "witness" else "objects")
                        lines = ["'" + n + "' does not depend on any axioms" for n in
                                 re.findall(r"^#print axioms (\S+)", f.read_text(), re.M)]
                        if m == "EqualAudit":
                            lines.append("checked the two unchanged client proofs, fresh bindings, provider, links and witnesses")
                        if m == "ShiftAudit":
                            lines += ["proof occurrence Theseus.Framework.Transport." + suffix +
                                      " in Stable also resolves in Theseus.Framework.TransportBody" for suffix in
                                      ("Shift.action.eq_1", "Action.mk.congr_simp")]
                        if m == "CompareCountdownAudit":
                            lines.append("proof occurrence Accumulator.Equal.remaining.eq_1 in CompareCountdownManual "
                                         "also resolves in CompareCountdownDirect")
                        log(m, "".join(x + "\n" for x in lines))
                    replay = "".join("replaying " + n + "\n" for n in names)
                    log("replay", replay)
                    self.assertEqual(b.extension(folder, tag, base, groups)["replay"], names)
                    if tag == "mutant":
                        with patch.dict(base["declarations"], {"B":"0"*64}), self.assertRaisesRegex(ValueError, "changed B"):
                            b.extension(folder, tag, base, groups)
                        (src / "lakefile.toml").write_bytes(b"altered")
                        with self.assertRaisesRegex(ValueError, "provider control source"):
                            b.extension(folder, tag, base, groups)
                        (src / "lakefile.toml").write_bytes(b.overlay()["lakefile.toml"])
                    log("replay", replay + "replaying Extra\n")
                    with self.assertRaisesRegex(ValueError, "replay"):
                        b.extension(folder, tag, base, groups)
                    log("replay", replay)
                    (dest / "untouched.olean").write_text("extra")
                    with self.assertRaisesRegex(ValueError, "unexpected"):
                        b.extension(folder, tag, base, groups)

    def test_charge_views(self):
        for row in (b.COM, b.SUB):
            counts = {str(p): 1 for p in b.source_files(row)}
            views = b.lenses(row, counts)
            self.assertEqual(list(views), b.CHARGE[row])
            for value in views.values():
                self.assertEqual(value["inclusiveTokens"], len(value["files"]))
            counts.pop(views[b.CHARGE[row][0]]["files"][0])
            with self.assertRaisesRegex(ValueError, "scope"):
                b.lenses(row, counts)
        with patch.object(b.runpy, "run_path", return_value={"count": lambda: {"id":"transport"}}), \
             patch.object(b, "output", return_value='{"id":"substitution"}'):
            with self.assertRaisesRegex(ValueError, "supplemental prices"):
                b.price(Path("/fixture"), b.COM)

    def test_serial_seal_and_failures(self):
        steps = [dict(name=n, argv=["fixture", n], env={}, cwd="synthetic") for n in ("compile", "observe")]
        job = dict(output="trial")
        slots = fixtures(b.SUB)
        def setup(folder, row):
            folder.mkdir()
            (folder / "fixture").write_text(row)
        def invoke(step, out, err):
            out.write(step["name"].encode())
            return 0
        pin = "a" * 64
        with tempfile.TemporaryDirectory(dir=HERE if not HERE.is_relative_to(b.w.ROOT) else None) as tmp, patch.object(b, "bind", return_value=job), \
             patch.object(b, "prepare", setup), patch.object(b, "steps", return_value=steps):
            root = Path(tmp)
            before = b.produce(root, {}, slots, job, pin, invoke, iter(range(1, 8)).__next__)
            folder = root / "trial"
            data = b.coverage.read(folder / "receipt.json", before["sha256"])
            def check():
                return b.seal(folder, b.SUB, job, pin, 1, 6, data["steps"])
            self.assertEqual(data, check())
            for field, bad in (("exit", False), ("startNs", 1), ("endNs", 99), ("argv", []), ("env", {"X":"1"})):
                with patch.dict(data["steps"][1], {field: bad}), self.assertRaises(ValueError):
                    check()
            (folder / "observe.stdout").write_text("other")
            with self.assertRaises(ValueError):
                check()
            job.update(output="bad")
            with self.assertRaises(ValueError):
                b.produce(root, {}, slots, job, pin, lambda *_: 1)
            self.assertTrue((root / "bad" / "failed.json").exists())
            self.assertFalse((root / "bad" / "receipt.json").exists())


class Review(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("process")))
        import test_b1_coverage as fixture
        f = fixture.Coverage
        self.addCleanup(f.doClassCleanups)
        f.setUpClass()
        self.enterContext(patch.object(b.coverage, "policies", return_value=f.policy))
        self.src = copy.deepcopy(f.source)
        for p in set().union(*(b.inputs(row) for row in b.TARGETS)):
            self.src["files"][str(p)] = dict(sha256=b.digest(b.w.ROOT/p))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.groups = {}
        self.paths = f.paths
        self.write = fixture.write
        self.lock = copy.deepcopy(f.lock)
        self.plan = copy.deepcopy(f.plan)
        self.lock["snapshot"] = self.write(f.paths[1], dict(schema="theseus.b1-source/1",
            kind="git-objects", source=self.src, count=len(self.src["files"]), checks={},
            sourceSha256=b.coverage.digest(b.coverage.encode(self.src)+b"\n")))
        for row in b.TARGETS:
            slots = [f.args[0][k] for k in f.series[row]]
            cmd = b.bind(self.root, self.src, slots, fresh=True)
            self.groups[row] = (slots, cmd)
            stage, = [s for s in self.plan["stages"] if s["jobs"][0]["keys"] == cmd["keys"]]
            stage["jobs"] = [cmd]

    def submit(self):
        self.lock["plan"] = self.write(self.paths[2], self.plan)
        return (*self.paths, self.write(self.paths[3], self.lock), self.root)

    def test_both_owners(self):
        self.assertEqual(b.approved(*self.submit()), (self.src,self.groups))
        for slots, job in self.groups.values():
            self.assertEqual(len(slots), 6)
            seq = list(b.steps(self.root/job["output"], slots[0]["row"]))
            self.assertEqual(len({s["name"] for s in seq}), len(seq))
            self.assertEqual(job["argv"], seq[0]["argv"])

    def test_changed_creation(self):
        self.groups[b.COM][1]["argv"].append("--other")
        with self.assertRaisesRegex(ValueError, "comparison route"):
            b.approved(*self.submit())

    def test_early_input_checks(self):
        data = self.root / "data"
        b.prepare(data, b.COM)
        where = data/"extra-mutant/overlay"
        step = next(s for s in b.steps(self.root, b.COM) if s["name"] == "mutant-write-BadOwnerB")
        b.before_use(data, step)
        (where/b.OWNER).write_bytes((b.w.ROOT/b.OWNER).read_bytes())
        with self.assertRaisesRegex(ValueError, "changed mutant input"):
            b.before_use(data, step)
        for action in ("install-A", "pair-Both", "verify-B"):
            with self.assertRaises((FileNotFoundError, ValueError)):
                b.before_use(data, dict(name=action))

    def test_changed_mutant(self):
        self.src["files"][str(b.OVERLAY)]["sha256"] = "0"*64
        slots, _ = self.groups[b.COM]
        with self.assertRaisesRegex(ValueError, "comparison input"):
            b.bind(self.root, self.src, slots)


if __name__ == "__main__":
    unittest.main()
