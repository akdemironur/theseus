"""All static command families on public bytes, with invented approvals. No execution."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_resolver as r
import test_b1_coverage as fixtures

c = r.c


class RequestedFiles(dict):
    """Record the union requested by the public binders, only while constructing a fixture."""
    def __missing__(self, name):
        p = r.ROOT / name
        assert not Path(name).is_absolute() and p.resolve(strict=True) == p and p.is_relative_to(r.ROOT)
        self[name] = dict(sha256=c.digest(p.read_bytes()))
        return self[name]


class Public(unittest.TestCase):
    def test_all_handlers(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")))
        f = fixtures.Coverage
        self.addCleanup(f.doClassCleanups)
        f.setUpClass()
        self.enterContext(patch.object(c, "policies", return_value=f.policy))
        release, snapshot, plan, review = f.paths
        scope, root, joins, expected = [plan.parent / n for n in ("scope", "jobs", "joins", "expected")]
        root.mkdir()
        joins.mkdir()
        options = dict(public=["joint", "residual-queue", "commit-ledger"], joins=str(joins),
                       prepared={case: dict(at=0, roots=[str(plan.parent / case)]) for case in ("erase", "combined")},
                       registry=dict(path=str(expected), sha256=fixtures.write(expected, {})))
        lock, driver, src = deepcopy((f.lock, f.plan, f.source))
        files = src["files"] = RequestedFiles(src["files"])
        files[str(r.SELF)]
        reader = r.adapter(src, "edit_review")
        for name in r.adapter(src, "edit_join").sources():
            files[name]
        public, score = r.adapter(src, "public"), r.adapter(src, "score")
        git = score.score.snapshot
        checks = dict(publicPolicies=git.POLICIES, publicClient=git.CLIENT_PIN)
        proof = public.proposal(root, src, public.specs(src, options["public"]))
        lock["gates"].extend(proof["gates"])
        lock["requires"].extend(proof["requires"])
        for i, job in enumerate(proof["jobs"].values()):
            driver["stages"].insert(-1, dict(name=f"proof-{i}", jobs=[job]))

        def proposal():
            lock["snapshot"] = fixtures.write(snapshot, dict(schema=git.SCHEMA, kind="git-objects",
                source=src, count=len(src["files"]), checks=checks, sourceSha256=c.digest(c.encode(src)+b"\n")))
            policy = {k: lock[k] for k in ("launch", "snapshot", "decisions", "gates")}
            return fixtures.write(scope, dict(policy, schema="theseus.b1-scope/1"))

        # One preparatory traversal to collect public files. The actual resolution
        # below reads a regular JSON dictionary twice with no fallback on missing keys.
        ctx = r.context(release, snapshot, scope, proposal(), root)
        ctx["src"] = src
        probe = r.candidates(ctx, options)
        self.assertEqual(probe["errors"], [])
        # The extra synthetic coverage-test gate has no implementation.
        incomplete = r.reconcile(ctx, probe)
        self.assertEqual([k for k in incomplete["unresolved"] if k.startswith("new/")], ["new/audit"])
        self.assertEqual(lock["gates"].pop(0), {"id":"audit","policy":"4"*64})
        self.assertEqual(lock["gates"], proof["gates"])
        synthetic, = [s for s in driver["stages"] if [j["keys"] for j in s["jobs"]] == [["new/audit"]]]
        driver["stages"].remove(synthetic)
        self.assertEqual([e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "checkpoint"],
                         ["checkpoint-2", "checkpoint-4", "checkpoint-7", "checkpoint-11"])
        self.assertEqual([e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "legacy-public"],
                         ["legacy/" + n for n in ("translations", "tutorial", "ordinary", "central-replay",
                                                 "synthetic-replay", "differential")])
        self.assertEqual([e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="legacy-generated"],
                         ["legacy/" + n for n in ("generator-checks", "proof-20261218", "proof-8731209", "proof-20261219",
              "proof-report", "frozen", "fresh", "replay-20261218", "replay-8731209", "replay-20261219",
              "replay-scalar", "replay-guard", "replay-reverse", "replay-selected", "replay-search",
              "replay-fifo", "aggregate", "fresh-replay-scalar", "fresh-replay-guard", "fresh-replay-reverse",
              "fresh-replay-selected", "fresh-replay-search", "fresh-replay-fifo", "fresh-aggregate")])
        self.assertEqual([e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="legacy-priced"],
                         ["legacy/" + n for n in ("measurement-legacy","measurement-framework","effort","stress")])
        self.assertEqual([e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="legacy-extensions"],
                         ["legacy/extension-" + n for n in ("sources","orders","ownership","conditions",
                          "exceptions","collections","owners","contracts","growth","workers")])
        self.assertEqual([e["job"]["keys"] for e in probe["entries"] if e["handler"]=="legacy-tables"],
                         [["legacy/tables"]])
        scaled = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="stress"]
        edges = [[x, y] for x,y in zip(scaled,scaled[1:])]
        self.assertEqual(len(edges),79)
        owners = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="invalidation"]
        self.assertEqual(owners,[k for k,s in ctx["slots"].items() if s["row"]=="invalidation"])
        self.assertEqual(len(owners),152)
        edges.extend([x,y] for x,y in zip(owners,owners[1:]))
        linked = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="linked-infer"]
        self.assertEqual(len(linked), 48)
        selectors = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="specialize"]
        self.assertEqual(len(selectors), 12)
        for kind in ("join", "normalize"):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == kind]
            self.assertEqual(len(group), 6)
            edges = [[x, y] for x, y in zip(group, group[1:])] + edges
        edges = [[x, y] for x, y in zip(selectors, selectors[1:])] + edges
        trace_edges = []
        for kind in ("certificate", "saturate", "prefix", "protected", "map", "counters"):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]==kind]
            self.assertEqual(len(group), 4)
            trace_edges.extend([x, y] for x, y in zip(group, group[1:]))
        for kind, total in (("editor", 2), ("physical", 9), ("plan", 8), ("binding", 4), ("lowering", 4)):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]==kind]
            self.assertEqual(len(group), total)
            trace_edges.extend([x, y] for x, y in zip(group, group[1:]))
        edges = trace_edges + edges
        edges = [[x, y] for x, y in zip(linked, linked[1:])] + edges
        apps = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="applications"]
        diagnostics = [k for k in apps if ctx["slots"][k]["row"] == "diagnostic-test"]
        self.assertEqual((len(apps), len(diagnostics)), (44, 22))
        edges.extend([x, y] for x, y in zip(diagnostics, diagnostics[1:]))
        walk = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "traversal"]
        self.assertEqual(len(walk), 36)
        for row in ("joint", "combine"):
            order = [k for k in walk if ctx["slots"][k]["row"] == row]
            self.assertEqual(len(order), 18)
            edges.extend([x, y] for x, y in zip(order, order[1:]))
        pure = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="pure"]
        self.assertEqual(len(pure),15)
        edges.extend([x, y] for x, y in zip(pure,pure[1:]))
        cleanup = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="cleanup"]
        self.assertEqual(len(cleanup),12)
        edges.extend([x,y] for x,y in zip(cleanup,cleanup[1:]))
        for kind in ("recovery", "loop-cleanup"):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == kind]
            self.assertEqual(len(group), 8)
            edges.extend([x, y] for x, y in zip(group, group[1:]))
        for kind in ("active", "recurrence"):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == kind]
            self.assertEqual(len(group), 4)
            edges.extend([x, y] for x, y in zip(group, group[1:]))
        helpers = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="lemma"]
        self.assertEqual(len(helpers), 9)
        edges.extend([x, y] for x, y in zip(helpers, helpers[1:]))
        shifts = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="transport"]
        self.assertEqual(len(shifts), 8)
        edges.extend([x, y] for x, y in zip(shifts, shifts[1:]))
        spatial = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="match"]
        self.assertEqual(len(spatial), 12)
        edges.extend([x, y] for x, y in zip(spatial, spatial[1:]))
        for kind, size in (("extract", 4), ("structural", 4), ("wand", 6), ("prune", 6),
                           ("views", 9), ("matcher-adapter", 8),
                           ("operators", 4), ("mixed", 4)):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == kind]
            self.assertEqual(len(group), size)
            edges.extend([x, y] for x, y in zip(group, group[1:]))
        paired = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="adapter"]
        self.assertEqual(len(paired), 15)
        edges.extend([x, y] for x, y in zip(paired, paired[1:]))
        for kind, count in (("refine", 4), ("potential", 2)):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]==kind]
            self.assertEqual(len(group), count)
            edges.extend([x, y] for x, y in zip(group, group[1:]))
        lifetimes = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="composition-law"]
        self.assertEqual(len(lifetimes),12)
        edges.extend([x, y] for x, y in zip(lifetimes,lifetimes[1:]))
        for kind in ("algorithm", "record-loop", "record-map", "record-reuse"):
            group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == kind]
            self.assertEqual(len(group), 4 if kind in ("record-map", "record-reuse") else 6)
            edges.extend([x, y] for x, y in zip(group, group[1:]))
        group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "record-change"]
        self.assertEqual(len(group), 2)
        edges.extend([x, y] for x, y in zip(group, group[1:]))
        group = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "tutorial-preparation"]
        self.assertEqual(len(group), 4)
        edges.extend([x, y] for x, y in zip(group, group[1:]))
        shadow = [e["job"]["keys"] for e in probe["entries"] if e["handler"]=="shadow"]
        self.assertEqual(list(map(len,shadow)),[1,1,1,3])
        self.assertEqual([k for ks in shadow for k in ks],[k for k,s in ctx["slots"].items() if s["row"]=="shadow"])
        stages = ["a5-check",*(ks[0] for ks in shadow)]
        edges = [[x,y] for x,y in zip(stages, stages[1:])] + edges
        launch = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "legacy-launch"]
        self.assertEqual(launch, ["legacy/pins", "legacy/launch-build"])
        edges.extend([[launch[0], launch[1]], [launch[1], "legacy/current-build"]])
        edges.append([k for k,v in ctx["slots"].items() if v["row"]=="decision"])
        archived = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "legacy-history"]
        self.assertEqual(archived, ["legacy/v1-build", "legacy/v2-build"])
        historical = ["legacy/" + n for n in (
            "ordinary",
                  "v1-build", "evaluation-controls", "v1-transfer", "v1-controls",
                  "v2-build", "v2-recheck", "v2-assisted", "v2-transfer", "v2-nested",
                  "v3-snapshot", "v3-round1-recheck", "v3-round1-assisted", "v3-nested", "v3-fresh-paired",
                  "v3-round2-recheck", "v3-round2-assisted", "v3-transfer", "v3-history-audit",
            "generator-checks")]
        inner = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "legacy-history-inner"]
        self.assertEqual(inner, [k for k in historical[1:-1] if k not in [*archived, "legacy/v3-snapshot"]])
        edges.extend([x,y] for x,y in zip(historical,historical[1:]))
        view = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"] == "legacy-v3-view"]
        self.assertEqual(view, ["legacy/v3-snapshot"])
        edges.append(["registry", view[0]])
        edges.append(["legacy/current-build", "generator-controls"])
        self.assertEqual([e["job"]["keys"] for e in probe["entries"] if e["handler"]=="modegate"],
                         [["generator-controls"], ["mode-freeze"]])
        self.assertEqual([e["job"]["keys"] for e in probe["entries"] if e["handler"]=="modeclose"],
                         [["fresh-open"], ["fresh-aggregate"], ["root-replays"]])
        support = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="assist"]
        again = [e["job"]["keys"][0] for e in probe["entries"] if e["handler"]=="confirm"]
        self.assertEqual(support,[k for k,v in ctx["slots"].items() if v["row"]=="assist"])
        self.assertEqual(again,["confirm/"+k for row in c.order.CONFIRM
                                for k,v in ctx["slots"].items() if v["row"]==row])
        for group in (["first-seal",*support],again):
            edges.extend([x,y] for x,y in zip(group,group[1:]))
        self.assertEqual(probe["requires"], edges+proof["requires"])
        lock["requires"].extend(edges)
        src["files"] = dict(files)
        proposed = r.resolve(release, snapshot, scope, proposal(), root, options)
        self.assertEqual(proposed["conflicts"], [])
        self.assertEqual(proposed["missingInputs"], {})
        self.assertEqual({e["handler"] for e in proposed["jobs"]}, set(r.HANDLERS))
        table = {e["owner"]: e["job"] for e in proposed["jobs"]}
        for stage in driver["stages"]:
            job, = stage["jobs"]
            key = job["keys"][0]
            if key in score.SEALS:
                job["output"] = key
            if key in table:
                stage["jobs"] = [table[key]]
        lock["plan"] = fixtures.write(plan, driver)
        pin = fixtures.write(review, lock)
        result = r.resolve(release, snapshot, review, pin, root, options, plan)
        self.assertEqual(result["conflicts"], [])
        self.assertEqual({e["owner"]: e["job"] for e in result["jobs"]}, table)
        closing = r.adapter(src,"complete")
        checked = c.check(release,snapshot,plan,review,pin)
        live = closing.Context(src,ctx["slots"],c.policies()[1],checked,result,None,None,None,None,None,[])
        book,names = closing.catalog(live)
        self.assertEqual(list(book),[e["owner"] for e in result["jobs"]])
        self.assertEqual(names,[k for k,v in ctx["slots"].items() if v["row"]=="acceptance"])
        counts = Counter(e["handler"] for e in result["jobs"])
        self.assertEqual(counts["seals"], 4)
        self.assertEqual(counts["selection"],1)
        self.assertEqual(table["selection"]["output"],"selection")
        self.assertIn("verification/deterministic/b1_draw.py",files)
        self.assertEqual((counts["first-pass"], counts["first-seal"]), (8,1))
        self.assertEqual(table["first-seal"]["output"],"first-seal")
        self.assertEqual([e["owner"] for e in proposed["jobs"] if e["handler"]=="first-pass"],
                         [k for k,s in ctx["slots"].items() if s["row"] in ("providers","combined-transfer","loop-transfer")])
        self.assertIn("verification/deterministic/b1_first.py",files)
        self.assertEqual([e["job"]["output"] for e in proposed["jobs"] if e["handler"] == "seals"],
                         list(score.SEALS))
        self.assertEqual(counts["diagnose"], 4)
        self.assertEqual(counts["maintenance"], 14)
        self.assertIn("verification/deterministic/b1_maint.py",files)
        self.assertEqual(counts["decision"], 2)
        self.assertEqual([e["job"]["output"] for e in result["jobs"] if e["handler"]=="decision"],
                         ["decision-fallback","decision-candidate"])
        self.assertIn("verification/deterministic/b1_decision.py",files)
        self.assertEqual(counts["complete"], 2)
        self.assertEqual([e["owner"] for e in result["jobs"] if e["handler"]=="complete"],
                         [k for k,s in ctx["slots"].items() if s["row"]=="acceptance"])
        self.assertEqual(result["jobs"][-1]["handler"],"complete")
        self.assertEqual(result["jobs"][-1]["job"]["output"],"delivery-independent-check")
        self.assertIn("verification/deterministic/b1_complete.py", files)
        self.assertEqual(counts["edit"], 100)
        self.assertEqual(counts["candidate"], 30)
        self.assertEqual(counts["stress"], 80)
        self.assertEqual(counts["invalidation"], 152)
        self.assertIn("verification/deterministic/b1_enclosing.py", files)
        self.assertIn("verification/deterministic/b1_itrace.py", files)
        self.assertIn("tests/framework/maintenance/IdleChallenge.lean", files)
        self.assertEqual(counts["panel"], 20)
        self.assertTrue(all(len(e["keys"]) == 2 for e in result["jobs"] if e["handler"] == "panel"))
        self.assertEqual(counts["traversal"], 36)
        self.assertEqual((counts["assist"],counts["confirm"]),(4,13))
        self.assertIn("verification/deterministic/b1_assist.py",files)
        self.assertEqual(counts["pure"], 15)
        self.assertEqual(counts["modes"], 80)
        for f in ("tests/framework/views/MixedAudit.lean","Theseus/Framework/Revalidate.lean",
                  "tests/framework/lowering/project.py","Theseus/Framework/LowerScopes.lean"):
            self.assertIn(f,files)
        for f in ("tests/framework/plan/MixOwnerMethod.lean","Theseus/Framework/Reconstruction.lean",
                  "Theseus/Library/Unique/Leave.lean","Theseus/Library/Unique/Cleanup.lean"):
            self.assertIn(f,files)
        for f in ("tests/framework/planner/GuardPop.lean","Theseus/Framework/SpatialPlan.lean",
                  "tests/framework/views/QueueDescription.lean","Theseus/Library/Queue/ClientStart.lean"):
            self.assertIn(f,files)
        for f in ("tests/framework/specification/DebitSource.lean","Theseus/Framework/SpecCheckMode.lean",
                  "tests/framework/synthesis/ChainCompareCaller.lean","Theseus/Framework/AuxiliaryMode.lean"):
            self.assertIn(f,files)
        for f in ("tests/framework/views/ChainLink.lean","tests/framework/invoke/CircularView.lean",
                  "Theseus/Framework/InvokeInstall.lean","Theseus/Framework/RecursiveView.lean"):
            self.assertIn(f,files)
        for f in ("fuzz/FifoContract.lean","tests/framework/protocol/ProtocolOpen.lean",
                  "tests/framework/views/RefineUnique.lean","examples/library/parallel_runtime.cpp"):
            self.assertIn(f,files)
        self.assertEqual(len([k for k in result["unresolved"] if k.startswith("mode/")]),0)
        self.assertIn("fuzz/examples/proofs.rs",files)
        self.assertIn("tests/framework/pure/ScalarBounds.lean",files)
        self.assertIn("examples/library/search_selection.cpp",files)
        self.assertIn("tests/framework/algorithms/SeekSchema.lean",files)
        self.assertIn("tests/framework/JointLoop.lean",files)
        self.assertIn("scripts/framework_replay.py",files)
        self.assertEqual((counts["wand"],counts["prune"]),(6,6))
        self.assertIn("tests/framework/pruning/prune.py", files)
        self.assertEqual(counts["cleanup"], 12)
        self.assertEqual((counts["recovery"], counts["loop-cleanup"]), (8, 8))
        self.assertEqual((counts["active"], counts["recurrence"]), (4, 4))
        for f in ("tests/framework/lifetime/ActiveCutResume.lean", "tests/framework/lifetime/GrowthActive.lean",
                  "tests/framework/synthesis/Recurrence.hpp", "Theseus/Framework/Recurrence.lean"):
            self.assertIn(f, files)
        self.assertIn("tests/framework/strict.cpp", files)
        self.assertIn("examples/library/mini_vector.hpp", files)
        self.assertIn("verification/deterministic/b1_projection.py", files)
        self.assertIn("tests/framework/pure/ChecksumCertificate.lean", files)
        self.assertIn("examples/library/conversion_method.cpp", files)
        self.assertEqual(counts["certificate"], 4)
        self.assertIn("verification/deterministic/b1_certificate.py", files)
        self.assertIn("tests/framework/pure/Proposals.lean", files)
        self.assertIn("Theseus/Framework/PureHints.lean", files)
        for kind in ("saturate", "prefix", "protected", "map", "counters"):
            self.assertEqual(counts[kind], 4)
        self.assertIn("verification/deterministic/b1_traces.py", files)
        self.assertIn("verification/deterministic/b1_map.py", files)
        self.assertIn("tests/framework/assembly/Origin.lean", files)
        self.assertIn("verification/deterministic/b1_counters.py", files)
        self.assertIn("Theseus/Framework/ProtocolCounters.lean", files)
        self.assertEqual(counts["editor"], 2)
        self.assertIn("verification/deterministic/b1_editor.py", files)
        self.assertIn("verification/deterministic/editor/check.py", files)
        self.assertIn("tests/framework/receipts/ReceiptCount.lean", files)
        self.assertIn("tests/framework/receipts/ReceiptReset.lean", files)
        self.assertEqual((counts["physical"], counts["plan"]), (9, 8))
        self.assertEqual((counts["binding"], counts["lowering"]), (4, 4))
        self.assertIn("verification/deterministic/b1_lowercuts.py", files)
        self.assertIn("tests/framework/lowering/project.py", files)
        self.assertIn("tests/framework/lowering/key.hpp", files)
        self.assertIn("tests/framework/lowering/EntryProof.lean", files)
        self.assertIn("verification/deterministic/b1_loopcuts.py", files)
        self.assertIn("tests/framework/PhysicalCalls.lean", files)
        self.assertIn("tests/framework/plan/RecipeDrain.lean", files)
        self.assertIn("tests/framework/pure/SaturateProposals.lean", files)
        self.assertIn("tests/framework/protocol/ProtocolPrefixAudit.lean", files)
        self.assertIn("tests/framework/protocol/ProtocolProtectedAudit.lean", files)
        self.assertEqual(counts["specialize"], 12)
        self.assertEqual((counts["normalize"], counts["join"]), (6, 6))
        self.assertIn("Theseus/Framework/Normalize.lean", files)
        self.assertIn("Theseus/Framework/Join.lean", files)
        self.assertIn("Theseus/Framework/Residual.lean", files)
        self.assertIn("tests/framework/residual/ResidualControls.lean", files)
        self.assertEqual(counts["lemma"], 9)
        self.assertEqual(counts["transport"], 8)
        self.assertEqual((counts["algorithm"], counts["record-loop"]), (6, 6))
        self.assertEqual((counts["record-map"], counts["record-reuse"]), (4, 4))
        self.assertEqual(counts["record-change"], 2)
        self.assertIn("verification/deterministic/b1_record_change.py", files)
        self.assertEqual(counts["tutorial-preparation"], 4)
        self.assertIn("verification/deterministic/b1_stamp.py", files)
        self.assertIn("verification/deterministic/tutorial/StampProvider.lean", files)
        self.assertIn("verification/deterministic/b1_records.py", files)
        self.assertIn("verification/deterministic/b1_projected_laws.py", files)
        self.assertIn("tests/framework/algorithms/CountReached.lean", files)
        self.assertEqual(counts["match"], 12)
        self.assertEqual((counts["extract"], counts["structural"]), (4, 4))
        self.assertIn("tests/framework/plan/ExtractionReplay.lean", files)
        self.assertIn("tests/framework/plan/ExtractionControls.lean", files)
        self.assertIn("tests/framework/ResourceLaws.lean", files)
        self.assertEqual(counts["views"], 9)
        self.assertEqual(counts["matcher-adapter"], 8)
        self.assertEqual((counts["operators"], counts["mixed"]), (4, 4))
        for f in ("Theseus/Applications/Seek/CursorOps.lean", "Theseus/Framework/MixedTable.lean",
                  "tests/framework/views/mixed_list.cpp", "tests/framework/clients/CombinedOpen.lean"):
            self.assertIn(f, files)
        self.assertIn("tests/framework/views/Queue.lean", files)
        self.assertIn("tests/framework/views/Unique.lean", files)
        self.assertIn("Theseus/Applications/Spatial.lean", files)
        self.assertIn("tests/framework/planner/GuardAudit.lean", files)
        self.assertIn("tests/framework/guarded_pop.cpp", files)
        self.assertIn("tests/framework/guarded_move.cpp", files)
        self.assertEqual(counts["adapter"], 15)
        self.assertEqual((counts["refine"], counts["potential"]), (4, 2))
        for f in ("tests/framework/views/RefineQueue.lean", "tests/framework/views/RefineUnique.lean",
                  "tests/framework/Potential.lean", "tests/framework/PotentialBounds.lean",
                  "Theseus/Framework/Refinement.lean", "Theseus/Framework/Potential.lean"):
            self.assertIn(f, files)
        self.assertIn("tests/framework/views/QueueDescription.lean", files)
        self.assertIn("tests/framework/views/Unique.lean", files)
        self.assertIn("tests/framework/clients/OwnerComplete.lean", files)
        self.assertIn("tests/framework/pair/equal/accumulator.hpp", files)
        self.assertEqual(counts["composition-law"],12)
        self.assertIn("tests/framework/lifetime/CompositionRuns.lean",files)
        self.assertIn("tests/framework/lifetime/InteractionCleanupFill.lean",files)
        self.assertIn("examples/library/member_failure.cpp",files)
        self.assertIn("tests/framework/shift/ShiftAudit.lean", files)
        self.assertIn("tests/framework/clients/CombinedWitness.lean", files)
        self.assertIn("Theseus/Framework/TransportBody.lean", files)
        self.assertIn("tests/framework/synthesis/ChainCompareControls.lean", files)
        self.assertEqual(counts["controls"], 6)
        self.assertEqual([j["keys"] for j in result["jobs"] if j["handler"]=="controls"],
                         [[k] for k,s in ctx["slots"].items() if s["row"]=="controls"])
        for dep in ("tests/framework/IntegralControls.lean", "tests/framework/Slots.lean",
                    "tests/framework/planner/GuardWitness.lean", "verification/deterministic/b1_control_terms.py"):
            self.assertIn(dep, files)
        self.assertEqual(counts["applications"], 44)
        self.assertIn("tests/framework/invoke/AuditCombined.lean", files)
        self.assertIn("tests/framework/invoke/AuditScopeCombined.lean", files)
        self.assertIn("tests/framework/invoke/active/One.lean", files)
        self.assertIn("tests/framework/invoke/active/jobs.json", files)
        self.assertIn("tests/framework/derived/owners/PairedBinding.lean", files)
        self.assertIn("tests/framework/diagnostics/DiagnosticAudit.lean", files)
        self.assertEqual(counts["linked-infer"], 48)
        self.assertFalse(any(row["row"] == "infer" for row in result["unresolvedByRow"]))
        self.assertIn("tests/framework/synthesis/links/TraceRule.lean", files)
        self.assertIn("tests/framework/synthesis/links/TurnNumeric.lean", files)
        self.assertIn("tests/framework/synthesis/links/ScanTrace.lean", files)
        for name in ("scan", "series", "progress", "checksum"):
            self.assertIn(f"tests/framework/synthesis/links/{name}.cpp", files)
        self.assertIn("examples/library/int_list.hpp", files)
        self.assertIn("tests/framework/synthesis/TemplateReverse.lean", files)
        self.assertEqual(counts["public"], len(proof["gates"]))
        self.assertFalse(result["openPrerequisites"])
        for file in ("b1_direct.py", "b1_barrier.py", "warm/jobcost.py"):
            self.assertIn(str(r.BASE / file), files)
        registered = [j for j in result["jobs"] if j["handler"] == "public"]
        self.assertEqual([j["job"] for j in registered], list(proof["jobs"].values()))
        self.assertTrue(all(j["controller"] == "b1_direct.produce" for j in registered))
        self.assertEqual(result["unresolved"],[])
        self.assertEqual(result["reservations"], result["boundKeys"])
        self.assertNotIn("driver-tests", result["unresolved"])
        self.assertEqual(counts["driver-tests"],1)
        self.assertIn("verification/deterministic/test_b1_driver_tests.py",files)
        self.assertFalse(result["acceptance"] or result["execution"])
        policy = reader.prepare(release, snapshot, plan, review, pin, root, joins, c.key(options))[-1]
        self.assertEqual(policy, result["semantic"]["policy"])
        self.assertEqual(result["semantic"]["proposedPin"], c.key(policy))
        self.assertEqual(list(root.iterdir()) + list(joins.iterdir()), [])
        first = next(e for e in result["jobs"] if e["handler"] == "edit")
        with patch.dict(table[first["owner"]]["env"], LEAN_PATH="/different"):
            changed = fixtures.write(plan, driver)
            changed_pin = fixtures.write(review, dict(lock, plan=changed))
            stale = r.resolve(release, snapshot, review, changed_pin, root, options, plan)
            self.assertEqual([e["family"] for e in stale["conflicts"]], ["edits"])
            self.assertEqual(stale["semantic"]["status"], "conflict")
            self.assertTrue(set(first["keys"]) <= set(stale["unresolved"]))
            self.assertFalse(any(e["handler"] == "edit" for e in stale["jobs"]))
        print(c.encode(dict(handlers=counts, files=len(files), jobs=len(table),
                            bound=result["boundKeys"], total=result["reservations"],
                            outstanding=result["unresolvedByRow"])).decode())


if __name__ == "__main__":
    unittest.main()
