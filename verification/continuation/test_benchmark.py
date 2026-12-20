"""Protocol controls on small deterministic records, with no compiler or prover."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import benchmark as bench
import framework_replay_parts as parts
import framework_pool
import panel_inputs as inputs
import predecessor as p
import test_dispatch
import test_framework_replay_parts as fixtures


class Panel(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.old = self.work / "evidence/proof"
        self.frozen = self.work / "evidence/frozen"
        self.launch = self.old / "tmp/sample"
        self.launch.mkdir(parents=True)
        (self.old / "000.log").write_text(str(self.launch)+"\n")
        self.done = {"proof-20261218": self.old, "frozen": self.frozen, "current-build": self.work}
        f = self.f = fixtures.Parts()
        self.addCleanup(f.doCleanups)
        f.setUp()
        plan, results, selected = [], [], []
        point = inputs.POINT
        new = self.launch / "new"
        new.mkdir()
        f.modules(new, "GuardFamily", point)
        for i, family in enumerate(inputs.FAMILIES):
            group = "guard" if not i else "selected"
            modern = self.frozen/"campaign"/group/"run"
            case = dict(family=family, shape=i, n=i+1, k=0)
            launch = self.launch/f"{i:03d}-{family}"
            dest = modern/f"{i if not i else i-1:03d}-{family}"
            (launch/"after").mkdir(parents=True)
            dest.mkdir(parents=True)
            for folder in (dest, launch):
                (folder/"case.cpp").write_text(family)
            source = p.digest(dest/"case.cpp")
            record = dict(kind="draw", point=point, case=case, stage="complete", after="pass",
                          sha256=source, spec={}, structure="synthetic")
            results.append(record)
            plan.append(["draw", point, case])
            A.write(launch/"manifest.json", record)
            opened = "" if not i else " " + family.capitalize() + "Open"
            f.modules(launch/"after", "Client Audit"+opened, family)
            f.modules(dest, f.r.TARGETS[family], family)
            row = dict(case=case, point=point, stage="pass")
            values = dict(source=source, spec=p.key({}), structure=A.plan.hash_text("synthetic"))
            if i:
                A.write(dest/"selection.json", dict(row, **values))
                selected.append(dict(case=case, point=point))
                A.write(modern/"summary.json", dict(planned=selected))
            else:
                A.write(dest/"result.json", dict(row, **{k+"_sha256": v for k,v in values.items()}))
                A.write(modern/"summary.json", dict(planned=[[case, point]], provider=dict(stage="pass")))
                provider = modern / "provider"
                provider.mkdir()
                f.modules(provider, f.r.PROVIDER, point)
        A.write(self.launch/"inputs.json", plan)
        A.write(self.launch/"results.json", results)

    def test_panel(self):
        roots = inputs.prepare(A, self.done, self.work/"panel")
        for root, count in zip(roots, [18, 47], strict=True):
            reader = parts.Reader(self.f.src, root, self.f.path)
            self.assertEqual(len(reader.names), 6)
            self.assertEqual(sum(len(reader.r.files(root, row, root.name)["modules"])
                                 for row in reader.plan.values()), count)
        (self.launch/"000-guard/case.cpp").write_text("other")
        self.assertRaisesRegex(ValueError, "copied C", inputs.prepare, A, self.done, self.work/"changed")

    def test_reference_in_another_panel(self):
        root = self.work/"generation"
        root.mkdir()
        info = dict(output=str(root))
        j = bench.Journal(root, info, A.Tree(), writing=True)
        for name in ("sample", "sample-seed"):
            trial, _ = j.lookup(name, dict(name=name))
            dest = trial.path/"result/job"
            dest.mkdir(parents=True)
            (dest/"receipt").write_text(name)
            j.finish(trial, "ok", {})
        job = root/"jobs/sample.0000/result/job"
        selected = dict(launches={}, legacy=str(self.old), generated=str(job), ledger=j.head)
        self.assertFalse(self.old.is_relative_to(root/"jobs"))
        expected = {"proof-20261218":dest, "frozen":job}
        self.assertEqual(bench.panel_roots(A, root, info, selected), expected)
        for key in ("ledger", "generated"):
            self.assertRaises(ValueError, bench.panel_roots, A, root, info, dict(selected, **{key:str(self.old)}))
        (dest/"receipt").write_text("changed")
        self.assertRaisesRegex(ValueError, "stale generation", bench.panel_roots, A, root, info, selected)

    def test_worker_recovery(self):
        roots = inputs.prepare(A, self.done, self.work/"panel")
        f = self.f
        requests = {}
        launch = framework_pool._Pool.start

        def recipe(root, name, out, path):
            requests[out.parent] = (root, name, out, path)
            return (sys.executable, "-I", "-B", "-c", "print('synthetic')")

        def staged(pool, job):
            # Mock just the two Lean children to exercise the exact merge and
            # readback logic. A small real child provides scheduler receipts.
            with (patch.object(f.r, "invoke", f.invoke), patch.object(parts, "frozen", return_value=f.r)):
                parts.worker(*requests[job.log.parent])
            launch(pool, job)

        memory = dict(test_dispatch.memory(), available_kib=2**24, mem_available_kib=2**24)
        with (p.lock(self.work/"lock", create=True) as lease, patch.object(parts, "command", recipe),
              patch.object(framework_pool._Pool, "start", staged),
              patch.object(framework_pool, "memory", return_value=memory), redirect_stdout(io.StringIO())):
            args = (A, self.done, f.src, f.path, roots[0], "test", self.work/"recovery", lease)
            result = bench.restart(*args, True)
            # A read-only pass must never need to run another child.
            with patch.object(framework_pool, "run", side_effect=AssertionError):
                self.assertEqual(result, bench.restart(*args, False))


if __name__ == "__main__":
    A = p.load(sys.argv.pop(1))
    unittest.main()
