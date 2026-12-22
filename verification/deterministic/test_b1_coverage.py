"""Real public matrix, invented driver, release and approvals. No jobs are executed."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as c
from matrix import check as reference


def write(file, data):
    raw = c.encode(data) + b"\n"
    file.write_bytes(raw)
    return c.digest(raw)


class Coverage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.paths = [Path(tmp.name).resolve() / n for n in ("release", "snapshot", "plan", "review")]
        launch, m, panel = cls.policy = c.policies()
        stages = ["pins", "launch-build", "current-build", "translations", "tutorial", "ordinary",
                  "v1-build", "evaluation-controls", "v1-transfer", "v1-controls",
                  "v2-build", "v2-recheck", "v2-assisted", "v2-transfer", "v2-nested",
                  "v3-snapshot", "v3-round1-recheck", "v3-round1-assisted", "v3-nested", "v3-fresh-paired",
                  "v3-round2-recheck", "v3-round2-assisted", "v3-transfer", "v3-history-audit",
                  "generator-checks", "central-replay",
                  "synthetic-replay", "differential", "measurement-legacy", "measurement-framework", "effort", "stress",
                  "proof-20261218", "proof-8731209", "proof-20261219", "proof-report", "frozen", "fresh",
                  "replay-20261218", "replay-8731209", "replay-20261219", "replay-scalar", "replay-guard",
                  "replay-reverse", "replay-selected", "replay-search", "replay-fifo", "aggregate",
                  "fresh-replay-scalar", "fresh-replay-guard", "fresh-replay-reverse", "fresh-replay-selected",
                  "fresh-replay-search", "fresh-replay-fifo", "fresh-aggregate", "extension-sources",
                  "extension-orders", "extension-ownership", "extension-conditions", "extension-exceptions",
                  "extension-collections", "extension-owners", "extension-contracts", "extension-growth",
                  "extension-workers", "tables"]
        launch["plan_sha256"] = write(cls.paths[0], dict(stages=stages, pending=[]))
        files = {c.BASE + name: dict(sha256=c.digest((c.HERE / name).read_bytes()))
                 for name in ("baseline-policy.json", c.MATRIX, c.PANEL, "b1_order.py", "b1_coverage.py")}
        files["example.py"] = dict(sha256="1" * 64)
        src = cls.source = dict(commit="2"*40, tree="3"*40, files=files)
        roster = dict(schema="theseus.b1-source/1", kind="git-objects", count=len(files),
                      checks={}, source=src, sourceSha256=c.digest(c.encode(src) + b"\n"))
        lock = cls.lock = dict(schema="theseus.coverage-review/1", launch=c.LAUNCH, decisions=[],
                               snapshot=write(cls.paths[1], roster), additional=[], ceiling=2,
                               requires=[], gates=[dict(id="audit", policy="4"*64)])
        _, *cls.args = c.obligations(*cls.policy, stages, src, [], lock["gates"])
        slots, groups, expected, series = cls.args
        cls.series = series
        lock["eligible"] = sorted(series["controls"][:2])

        # Build a candidate order independently of the partial-order checks.
        keys = ["driver-tests", *series["overlap"], "a5-check"]
        seen = {"preserve", "overlap"}
        for phase in (2, 4, 7, 11):
            for row in m["rows"]:
                if row["id"] not in seen and row.get("due", row["phase"]) <= phase:
                    seen.add(row["id"])
                    keys.extend(series[row["id"]])
            keys.append(f"checkpoint-{phase}")
        built = series["legacy"].index("legacy/current-build") + 1
        keys += ["engine-freeze", "contract-seal", "client-seal", "transfer-publication",
                 *series["automatic"], "public-score", "selection",
                 *series["providers"], *series["combined-transfer"], *series["loop-transfer"],
                 "first-seal", *series["assist"], *series["maintenance"], *series["noise"],
                 *series["impact"], *series["decision"], series["acceptance"][0],
                 *series["legacy"][:built], "registry", *series["legacy"][built:],
                 *series["packages"], *series["workflow"],
                 *series["confirm"], "generator-controls", "mode-freeze"]
        for part in ("boundaries", "fixed", "fixed-check", "fresh", "fresh-check"):
            if part == "fresh":
                keys.append("fresh-open")
            keys.extend(f"mode/{mname}/{part}" for mname in m["modes"])
        keys += ["fresh-aggregate", "root-replays", *series["review"], series["acceptance"][1]]
        assert set(keys) == set(expected) and len(keys) == len(expected)
        waves = []
        for i, k in enumerate(keys):
            children = groups.get(k, [k])
            if children[0] != k:
                continue
            job = dict(keys=children.copy(), revision=expected[k]["revision"], lane=expected[k]["lane"],
                       policy=c.key([expected[t] for t in children]),
                       condition=slots.get(k, {}).get("condition"),
                       argv=["example", k], env={}, output=f"out-{i}")
            waves.append(dict(name=f"stage-{i}", jobs=[job]))
        cls.plan = dict(schema="theseus.b1-plan/1", commit=src["commit"], tree=src["tree"],
                        driver="example.py", pending=[], stages=waves)

    def setUp(self):
        self.candidate, self.review = deepcopy((self.plan, self.lock))
        self.waves = self.candidate["stages"]
        self.at = {k: i for i, stage in enumerate(self.waves) for k in stage["jobs"][0]["keys"]}

    def job(self, name):
        return self.waves[self.at[name]]["jobs"][0]

    def verify(self):
        return c.reconcile(self.policy[1], self.candidate, self.review, self.source, *self.args)

    def test_public(self):
        m = reference.load()
        for decisions in ([], ["joint"], ["maintenance", "packages"]):
            with self.subTest(decisions=decisions):
                inv = c.public(decisions)
                self.assertEqual(reference.expand(m, decisions=decisions)["slots"], inv["slots"])
                self.assertEqual(sorted(map(len, inv["controllers"])), [2]*21 + [3]*5 + [5, 6, 6, 10])
        self.assertEqual(len(c.public([])["slots"]), 890)
        for d in (["unknown"], ["impact"], ["joint", "joint"]):
            with self.assertRaisesRegex(ValueError, "invalid decision"):
                c.public(d)

    def test_preparation(self):
        scope = {k: self.review[k] for k in ("launch", "snapshot", "decisions", "gates")}
        scope["schema"] = "theseus.b1-scope/1"
        path = self.paths[3]
        pin = write(path, scope)
        with patch.object(c, "policies", return_value=self.policy):
            report = c.reservations(*self.paths[:2], path, pin)
        self.assertEqual(len(report["jobs"]), 1014)
        self.assertEqual(report["series"], self.series)
        for job in report["jobs"]:
            actual = self.job(job["keys"][0])
            self.assertEqual(job, {k: actual[k] for k in job})
        self.assertEqual(sum(len(row["keys"]) for row in report["jobs"]), 1068)

    def test_public_bindings(self):
        # Real local paths and serial command descriptors, synthetic roster and driver.
        import subprocess
        import b1_public as public
        import b1_score as score
        with tempfile.TemporaryDirectory() as tmp, patch.object(c, "policies", return_value=self.policy), \
                patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected launch")):
            root = Path(tmp).resolve()
            snapshot, scope, plan, review = [root / n for n in ("roster", "scope", "plan", "review")]
            src = deepcopy(self.source)
            names = ["joint", "residual-queue", "commit-ledger"]
            for name in names:
                with public.phases.register(name):
                    for path, h in public.c.manifest([name])["files"].items():
                        src["files"][path] = dict(sha256=h)
            for path in [public.SELF, public.SELECTOR, c.BASE + "matrix/check.py",
                         c.BASE + "pair/generate.py", public.b1_registry.SELF, score.SELF,
                         c.BASE + "transfer/public_score.py", "lean-toolchain"]:
                src["files"][path] = dict(sha256=c.digest((public.c.ROOT / path).read_bytes()))
            git = score.score.snapshot
            checks = dict(publicPolicies=git.POLICIES, publicClient=git.CLIENT_PIN)
            source = dict(schema=git.SCHEMA, kind="git-objects", source=src, count=len(src["files"]),
                          checks=checks, sourceSha256=c.digest(c.encode(src) + b"\n"))
            self.review["snapshot"] = write(snapshot, source)
            bundle = public.proposal(root, src, public.specs(src, names))
            self.assertEqual(list(bundle["jobs"]), [public.PARTIAL, *names])
            self.review["gates"].extend(bundle["gates"])
            self.review["requires"].extend(bundle["requires"])
            for i, job in enumerate(bundle["jobs"].values()):
                self.waves.insert(-1, dict(name=f"proof-{i}", jobs=[job]))
            scope_doc = {f: self.review[f] for f in ("launch", "snapshot", "decisions", "gates")}
            scope_pin = write(scope, dict(scope_doc, schema="theseus.b1-scope/1"))
            release = self.paths[0]
            auto, = self.series["automatic"]
            for k in score.SEALS:
                self.job(k)["output"] = k
            observed = score.propose(release, snapshot, scope, scope_pin, root)
            for k, job in zip([auto, score.SCORE], observed, strict=True):
                self.job(k).update(job)

            def approve():
                self.review["plan"] = write(plan, self.candidate)
                pin = write(review, self.review)
                routes = dict(c.check(release, snapshot, plan, review, pin)["final"])
                public.routes(bundle, self.review, routes)
                rev, slot, subset = score.approved(release, snapshot, plan, review, pin, root)
                self.assertEqual(rev["planSha256"], self.review["snapshot"])
                self.assertEqual(slot, auto)
                self.assertEqual(subset[score.NEXT], routes[score.NEXT])

            approve()
            with patch.dict(self.job(auto), argv=["other", "stack"]):
                with self.assertRaisesRegex(ValueError, "reviewed route"):
                    approve()
            with patch.dict(bundle["jobs"]["joint"], argv=["other", "proof"]):
                # Keep the independent expectation intact.
                expected = public.proposal(root, src, public.specs(src, names))
                self.review["plan"] = write(plan, self.candidate)
                pin = write(review, self.review)
                routes = dict(c.check(release, snapshot, plan, review, pin)["final"])
                with self.assertRaisesRegex(ValueError, "public route"):
                    public.routes(expected, self.review, routes)

    def test_binding(self):
        self.review["plan"] = write(self.paths[2], self.candidate)
        pin = write(self.paths[3], self.review)
        with patch.object(c, "policies", return_value=self.policy):
            result = c.check(*self.paths, pin)
            self.assertEqual(result["status"], "planning-only")
            self.assertEqual(len(result["final"]), len(self.args[2]))
            self.assertEqual(len(result["historical"]["preserve"]["requires"]), 69)
            for path in self.paths:
                previous = path.read_bytes()
                path.write_bytes(previous + b" ")
                with self.assertRaisesRegex(ValueError, "changed"):
                    c.check(*self.paths, pin)
                path.write_bytes(previous)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "bad"
            path.write_bytes(b'{"x":1,"x":2}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                c.read(path, c.digest(path.read_bytes()))

    def test_group_and_supplement(self):
        k = self.series["controls"][0]
        i = self.at[k]
        self.review["additional"].append(dict(after=self.waves[i-1]["name"],
                                              job=self.waves.pop(i)["jobs"][0]))
        routes = self.verify()
        self.assertEqual(routes[k]["kind"], "additional")
        inspected = [routes[k] for k in self.series["diagnose"]]
        self.assertEqual([r["ordinal"] for r in inspected], [0, 1, 2]*4)
        self.assertEqual(len({r["command"] for r in inspected}), 4)
        for row in ("overlap", "workflow", "invoke", "substitution", "composition"):
            members = [routes[key] for key in self.series[row]]
            self.assertEqual(len({r["command"] for r in members}), 1)
            self.assertEqual([r["ordinal"] for r in members], list(range(len(members))))
        self.review["additional"][0]["after"] = "missing"
        with self.assertRaisesRegex(ValueError, "missing obligations"):
            self.verify()

    def test_parallel(self):
        a, b = self.series["controls"][:2]
        self.waves[self.at[a]]["jobs"].extend(self.waves.pop(self.at[b])["jobs"])
        routes = self.verify()
        self.assertEqual(routes[a]["wave"], routes[b]["wave"])
        self.review["requires"] = [[a, b]]
        with self.assertRaisesRegex(ValueError, "out of order"):
            self.verify()
        self.review.update(requires=[], eligible=[a])
        with self.assertRaisesRegex(ValueError, "unapproved parallel"):
            self.verify()
        self.review.update(ceiling=1)
        with self.assertRaisesRegex(ValueError, "excess workers"):
            self.verify()

    def test_barriers(self):
        def move(first, second):
            a, b = self.at[first], self.at[second]
            self.assertLess(a, b)
            self.waves.insert(a, self.waves.pop(b))
        s = self.series
        for first, second, error in [
            ("legacy/current-build", "registry", "current-build before registry"),
            ("registry", s["packages"][0], "registry before installation"),
            ("mode/specification/fixed-check", "fresh-open", "all fixed groups"),
            ("fresh-open", "mode/spatial/fresh", "seed sealing"),
            ("mode/specification/fresh-check", "fresh-aggregate", "isolated checks"),
            (s["loop-transfer"][-1], "first-seal", "complete first"),
            ("first-seal", s["assist"][0], "assistance"),
            ("selection", s["providers"][0], "selection"),
            ("engine-freeze", "contract-seal", "engine-freeze before contract-seal"),
            ("contract-seal", "client-seal", "contract-seal before client-seal"),
            ("client-seal", "transfer-publication", "client-seal before transfer-publication"),
            ("transfer-publication", s["automatic"][0], "publication before public attempt"),
            (s["automatic"][0], "public-score", "public attempt before score"),
            ("public-score", "selection", "public-score before selection"),
            (s["providers"][-1], s["combined-transfer"][0], "combined client"),
            (s["noise"][-1], s["impact"][0], "crossover"),
            (s["joint"][-1], "checkpoint-4", "checkpoint-4"),
            (s["packages"][-1], s["workflow"][0], "installation"),
            (s["review"][0], s["acceptance"][-1], "independent check")]:
            with self.subTest(second=second):
                old = self.waves.copy()
                move(first, second)
                with self.assertRaisesRegex(ValueError, error):
                    self.verify()
                self.waves[:] = old

    def test_public_receipts(self):
        # Independent of driver order and argv. A same-wave pair also
        # fails even if every finish is reported as successful.
        order = ["engine-freeze", "contract-seal", "client-seal", "transfer-publication",
                 *self.series["automatic"], "public-score", "selection"]
        for a, b in zip(order, order[1:]):
            with self.subTest(left=a, right=b), self.assertRaisesRegex(ValueError, "out of order"):
                c.order.validate(self.policy[1], self.series, {**self.at, b: self.at[a]}, [], [])
        # The former plan ran before sealing the generic client.
        self.waves.insert(self.at["client-seal"], self.waves.pop(self.at[self.series["automatic"][0]]))
        with self.assertRaisesRegex(ValueError, "publication before public attempt"):
            self.verify()

    def test_corruption(self):
        s = self.series
        for k, changes, error in [
            ("driver-tests", {"argv": ["tool", "--thr=1"]}, "partial"),
            ("driver-tests", {"output": self.job("registry")["output"]}, "aliased"),
            ("driver-tests", {"argv": self.job("registry")["argv"]}, "aliased"),
            ("registry", {"env": {"A-B": "1"}}, "malformed"),
            ("registry", {"keys": ["unknown"]}, "unknown"),
            (s["impact"][0], {"policy": "9"*64}, "stale"),
            (s["impact"][0], {"revision": self.source["commit"]}, "stale"),
            (s["overlap"][0], {"keys": s["overlap"][:1]}, "split"),
            (s["workflow"][0], {"keys": s["workflow"][::-1]}, "reordered"),
            (s["diagnose"][0], {"keys": s["diagnose"][:2]}, "split"),
            (s["diagnose"][0], {"keys": s["diagnose"][:3][::-1]}, "reordered"),
            (s["invoke"][0], {"keys": s["invoke"][:2]}, "split"),
            (s["substitution"][0], {"keys": s["substitution"][:3]}, "split"),
            (s["composition"][0], {"keys": s["composition"][::-1]}, "reordered"),
            (s["shadow"][-1], {"condition": None}, "condition"),
            (s["noise"][0], {"lane": "independent"}, "stale")]:
            with self.subTest(key=k, mutation=error), patch.dict(self.job(k), changes):
                with self.assertRaisesRegex(ValueError, error):
                    self.verify()
        with patch.dict(self.candidate, pending=["gap"]), self.assertRaisesRegex(ValueError, "incomplete"):
            self.verify()
        self.waves.pop(self.at[s["confirm"][0]])
        with self.assertRaisesRegex(ValueError, "missing obligations"):
            self.verify()

    def test_within_wave(self):
        first, second = self.series["diagnose"][:6:3]
        self.review["eligible"] = sorted([first, second])
        self.waves[self.at[first]]["jobs"].extend(self.waves.pop(self.at[second])["jobs"])
        with self.assertRaisesRegex(ValueError, "before"):
            self.verify()

    def test_merge_order(self):
        left, right = self.series["controls"][:2]
        a, b = self.at[left], self.at[right]
        self.waves[a], self.waves[b] = self.waves[b], self.waves[a]
        with self.assertRaisesRegex(ValueError, "wrong merge order controls"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
