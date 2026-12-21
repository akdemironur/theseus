"""Mutation controls on generated installs and on read-only verification data."""
import argparse
from copy import deepcopy
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c


class Sources(unittest.TestCase):
    """Create source-only fixture trees under TMPDIR. Run no package commands."""

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.expected = c.expectations("Both")
        self.packages = self.project / "packages"
        for name, bundle in self.expected.items():
            folder = self.packages / name
            for member, _ in bundle["files"]:
                dst = folder / "src" / member
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(c.ROOT / member, dst)
            (folder / "bundle.json").write_bytes(c.encoded(bundle))

    def inspect(self):
        return c.installed(self.project, "Both", self.expected)

    def change(self, name, edit, error):
        path = self.packages / name / "bundle.json"
        data = c.read(path)
        edit(data)
        path.write_bytes(c.encoded(data))
        with self.assertRaisesRegex(ValueError, error):
            self.inspect()

    def test_inventory(self):
        plans, files, imports = self.inspect()
        self.assertEqual([p["name"] for p in plans], ["A", "B", "Both"])
        self.assertEqual((len(files), len(imports)), (78, 66))

    def test_no_prerequisite(self):
        (self.packages / "A").rename(self.project / "elsewhere")
        with self.assertRaisesRegex(ValueError, "installed packages"):
            self.inspect()

    def test_wrong_version(self):
        self.change("Both", lambda b: b["plan"]["needs"][0].update(version=2), "plan")

    def test_conflicting_map(self):
        self.change("B", lambda b: b["plan"].update(exports=["Accumulator"]), "plan")

    def test_duplicate_field(self):
        path = self.packages / "A/bundle.json"
        path.write_bytes(b'{"plan":{},' + path.read_bytes()[1:])
        with self.assertRaisesRegex(ValueError, "duplicate field"):
            self.inspect()

    def test_unlisted_object(self):
        (self.packages / "A/src/accidental.olean").write_bytes(b"old")
        with self.assertRaisesRegex(ValueError, "unexpected"):
            self.inspect()

    def test_outside_link(self):
        (self.packages / "B/extra").symlink_to(self.project)
        with self.assertRaisesRegex(ValueError, "special file"):
            self.inspect()

    def test_stale_verifier(self):
        self.change("A", lambda b: b["pins"].reverse(), "engine pins")

    def test_rehashed_edit(self):
        target = self.packages / "A/src/examples/deterministic/count.hpp"
        target.write_bytes(target.read_bytes().replace(b"++hits", b"hits = hits + 1"))
        def edit(b):
            for entry in b["files"]:
                if entry[0].endswith("/count.hpp"):
                    entry[1] = c.digest(target)
        self.change("A", edit, "authorized bundle")

    def test_missing_include(self):
        plans, files, _ = self.inspect()
        del files["examples/deterministic/b/owner.hpp"]
        with self.assertRaisesRegex(ValueError, "missing include"):
            c.quoted(files, plans[-1]["translations"][0])

    def test_swapped_include_order(self):
        plans, files, _ = self.inspect()
        unit = plans[-1]["translations"][1]
        unit["includes"][0] = "examples/deterministic/ba"
        with self.assertRaisesRegex(ValueError, "include order"):
            c.quoted(files, unit)

    def test_hidden_provider(self):
        plans, files, _ = self.inspect()
        path = files["tests/framework/clients/OwnerClient.lean"]
        path.write_bytes(b"import OwnerProvider\n" + path.read_bytes())
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            c.declarations(files, plans)

    def test_private_registration(self):
        plans, files, _ = self.inspect()
        path = files["tests/framework/clients/OwnerProvider.lean"]
        with path.open("a") as f:
            f.write("\nattribute [cpp_operation] Owner.Provider.get\n")
        with self.assertRaisesRegex(ValueError, "package registration"):
            c.declarations(files, plans)


class Records(unittest.TestCase):
    """Change data returned to the reader only. Never write in evidence paths."""

    @classmethod
    def setUpClass(cls):
        if not args.target:
            raise unittest.SkipTest("supply TARGET PROJECT OUT for actual verification controls")
        cls.expected = c.expectations(args.target, args.trusted_source, args.frozen)
        cls.params = c.installed(args.project, args.target, cls.expected)
        cls.report = cls.validate()
        cls.first = next(iter(cls.report["invocations"]))
        cls.native = next(job for job in cls.report["invocations"] if job.startswith("check-"))
        cls.witness = next(k for k, v in cls.report["modules"].items() if v == "witness")

    @classmethod
    def validate(cls):
        return c.check_output(args.output, args.prefix, *cls.params, cls.expected, False)

    def change(self, rel, edit, reason):
        path = args.output / rel
        if path.suffix == ".json":
            old = c.read
            def changed(p):
                v = old(p)
                return edit(deepcopy(v)) if p == path else v
            fixture = patch.object(c, "read", changed)
        else:
            read_text = Path.read_text
            def text(p, *a, **kw):
                s = read_text(p, *a, **kw)
                return edit(s) if p == path else s
            fixture = patch.object(Path, "read_text", text)
        with fixture, self.assertRaisesRegex(ValueError, reason):
            self.validate()

    def test_open_before_provider(self):
        self.change(f"logs/{self.first}/command.json", lambda x: dict(x, LEAN_PATH="private:" + x["LEAN_PATH"]),
                    "invocation or visibility")

    def test_witness_isolation(self):
        self.change(f"logs/{self.witness}/command.json",
                    lambda x: dict(x, LEAN_PATH=x["LEAN_PATH"] + ":" + str(args.output / "proofs")),
                    "invocation or visibility")

    def test_changed_readback_flags(self):
        self.change(f"logs/{self.native}/command.json", lambda x: dict(x, args=x["args"] + ["--write"]),
                    "invocation or visibility")

    def test_role_reordered(self):
        self.change(f"logs/{self.native}/status.json", lambda x: dict(x, startMs=1), "invalid order")

    def test_stale_artifact(self):
        self.change(f"logs/{self.first}/status.json", lambda x: dict(x, sha256="0" * 64), "status")

    def test_dropped_control(self):
        self.change("verified.json", lambda x: x[:-1], "verified claims")

    def test_removed_scope_check(self):
        self.change("PackageAudit.lean", lambda s: s.replace("checkScope", "skip"), "generated audit")

    def test_forbidden_axiom(self):
        self.change("logs/PackageAudit/stdout", lambda s: s.replace("propext", "sorryAx"), "unexpected axioms")

    def test_lost_replay(self):
        self.change("logs/replay/stdout", lambda s: s.partition("\n")[2], "kernel replay")

    def test_repeated_replay(self):
        self.change("logs/replay/stdout", lambda s: s + s.partition("\n")[0] + "\n", "kernel replay")

    def test_invocation_contract(self):
        if args.target != "Both":
            self.skipTest("combined application only")
        self.change("logs/tests.framework.invoke.Combined/stdout",
                    lambda s: s.replace('"required"', '"closed"'), "integrated command output")
        self.change("logs/tests.framework.invoke.InstallCombined/stdout",
                    lambda s: s.replace("destroyAB", "destroyBA"), "integrated command output")
        self.change("logs/tests.framework.invoke.AuditCombined/stdout",
                    lambda s: s.partition("\n")[2], "integrated endpoint matches")

    def test_selection_excludes_later_objects(self):
        with self.assertRaisesRegex(ValueError, "unexpected"):
            c.check_output(args.output, args.prefix, *self.params, self.expected, True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=c.GROUPS)
    parser.add_argument("project", nargs="?", type=c.canonical)
    parser.add_argument("output", nargs="?", type=c.canonical)
    parser.add_argument("--prefix", type=c.canonical, default=c.default_prefix())
    auth = parser.add_mutually_exclusive_group()
    auth.add_argument("--trusted-source", type=c.canonical)
    auth.add_argument("--frozen", type=c.regular)
    args = parser.parse_args()
    if bool(args.target) != bool(args.project) or bool(args.project) != bool(args.output):
        parser.error("supply TARGET PROJECT OUT together")
    unittest.main(argv=sys.argv[:1], verbosity=2)
