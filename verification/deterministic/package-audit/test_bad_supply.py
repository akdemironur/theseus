"""In-memory mutations only. Pass the RELINK and REJECTED directories."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bad_supply as b

DATA = None


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if DATA is None:
            raise unittest.SkipTest("supply both retained directories")
        cls.edit, cls.out = DATA
        cls.prefix = b.c.default_prefix()
        cls.checked = b.review(cls.edit, cls.out, cls.prefix)
        cls.cli = cls.checked["input"]["cli"]

    def reject(self, path, payload, reason):
        path = self.out / path
        original = path.read_bytes()
        if isinstance(payload, str):
            payload = payload.encode()
        elif not isinstance(payload, bytes):
            payload = b.c.encoded(payload)
        self.assertNotEqual(payload, original)
        read_bytes, digest = Path.read_bytes, b.digest

        def data(p):
            return payload if p == path else read_bytes(p)

        # The large, unchanged workspace importer was hashed by setUpClass.
        with patch.object(Path, "read_bytes", data), patch.object(
                b, "digest", lambda p: self.cli if p == b.CLI else digest(p)):
            with self.assertRaisesRegex(ValueError, reason):
                b.review(self.edit, self.out, self.prefix)

    def test_jobs(self):
        jobs = self.checked["invocations"]
        self.assertEqual(len(jobs), 19)
        self.assertEqual([k for k, j in jobs.items() if j["status"]["exit"]], ["Accumulator"])
        self.assertEqual(len(self.checked["reports"]), 8)
        self.assertEqual(len(self.checked["nativeDelta"]), 5)
        self.assertEqual(self.checked["newBodyCredits"], 0)

    def test_staging(self):
        for name in (b.CONTRACT, b.ISSUER, b.SITES, "examples/deterministic/b/owner.hpp"):
            with self.subTest(name=name):
                self.reject(name, (self.out / name).read_bytes() + b" ", "independent copy")
        self.reject(b.r.EDIT, (self.edit / "work" / b.r.EDIT).read_bytes(), "header delta")
        doc = b.read(self.out / "input.json")
        self.reject("input.json", dict(doc, cli="0" * 64), "translation input")
        for mod in b.NATIVE:
            path = "native/" + mod + ".lean"
            with self.subTest(name=mod):
                # Retain the changed stamp but restore the prior executable term.
                original = (self.edit / "work" / path).read_text()
                stale = original.replace(self.checked["priorHeader"], doc["changed"])
                self.reject(path, stale, "native delta " + mod)
        self.reject("native/AB.lean", (self.out / "native/AB.lean").read_bytes() + b" ", "native delta")

    def test_visibility(self):
        for name, flag in [("Accumulator", "--trust=999"), ("check-BA", "--write"),
                           ("write-ClientAB", "-DADD_ONE")]:
            path = f"logs/{name}/command.json"
            cmd = b.read(self.out / path)
            self.reject(path, dict(cmd, args=cmd["args"] + [flag]), "command or visibility")
        for name in ("BadSites", "Accumulator", "sitesReplay"):
            path = f"logs/{name}/command.json"
            cmd = b.read(self.out / path)
            self.reject(path, dict(cmd, LEAN_PATH=str(self.edit / "work/proofs") + ":" +
                                    cmd["LEAN_PATH"]), "command or visibility")

    def test_stages(self):
        for name, changes in [("A", {"exit": 1}), ("check-AB", {"sha256": "0" * 64}),
                              ("Accumulator", {"exit": 0}), ("Accumulator", {"exit": True}),
                              ("Accumulator", {"sha256": "0" * 64}), ("BadSites", {"startMs": 1}),
                              ("sitesReplay", {"elapsedMs": -1})]:
            path = f"logs/{name}/status.json"
            self.reject(path, dict(b.read(self.out / path), **changes), "status|order")
        self.reject("logs/check-BA/stderr", "unused warning", "unexpected stderr")
        self.reject("logs/write-ClientBA/stdout", "", "translation write")
        self.reject("logs/AB/stdout", "error: unrelated failure", "unexpected diagnostic")
        self.reject("logs/sitesReplay/stdout", "", "replay acknowledgements")
        path = "logs/nativeReplay/stdout"
        lines = (self.out / path).read_text().splitlines(True)
        self.reject(path, "".join(lines[1:] + lines[-1:]), "replay acknowledgements")

    def test_diagnostics(self):
        path = "logs/Accumulator/stdout"
        raw = (self.out / path).read_text()
        for old, new in [(" } 2)", " } 1)"), ("Value.num 1", "Value.num 2"), ("111:39", "112:39"),
                         ("sorryAx, ", ""), ("Eval.lit", "Eval.member")]:
            self.reject(path, raw.replace(old, new), "literal mismatch")
        self.reject(path, raw + "error: unresolved module\n", "literal mismatch")
        path = "logs/BadSites/stdout"
        raw = (self.out / path).read_text()
        self.reject(path, raw.replace("rejectBA", "rejectAB"), "wrong axiom declaration")
        self.reject(path, raw.replace("propext", "sorryAx"), "unexpected axioms")
        self.reject(path, "\n".join(raw.splitlines()[:-1]), "missing or extra axiom")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    DATA = tuple(b.canonical(s) for s in sys.argv[1:])
    unittest.main(argv=sys.argv[:1], verbosity=2)
