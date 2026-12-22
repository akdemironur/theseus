"""Unit data only. No real plan expansion, review, receipt or process."""
import copy
from collections import defaultdict
import inspect
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace as NS
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_resolver as r


def reservation(*keys):
    return dict(keys=list(keys), revision="a" * 40, lane="serial", condition=None, policy=r.key(list(keys)))


def descriptor(base):
    tag = base["keys"][0].replace("/", "-")
    if tag.startswith("slot-") and len(tag) == 69:
        tag = "edit-" + tag[5:]
    return dict(base, argv=["fixture", tag], env={"PATH": "/example"}, output=tag)


def fixture():
    slots, by_row, reserved = {}, {}, {}
    def register(*keys):
        reserved[keys[0]] = reservation(*keys)
    def add(name, n, group=1):
        ids = by_row[name] = ["slot/" + name + str(i) for i in range(n)]
        for i, k in enumerate(ids):
            slots[k] = dict(slot=k[5:], row=name, arm="normal", protocol="compare", condition=None)
        for i in range(0, n, group):
            register(*ids[i:i+group])
    register("driver-tests")
    for name, n in [("overlap", 5), ("invoke", 10), ("composition", 6), ("substitution", 6), ("workflow", 2)]:
        add(name, n, n)
    for row, arms in [("edit", ["clean", "warm-lake", "warm-reuse"]), ("reuse", ["declaration-only", "subproof"])]:
        by_row[row] = []
        for case in ("edit-a", "edit-b"):
            for trial in range(1, 6):
                for order, arm in enumerate(arms if trial%2 else reversed(arms)):
                    for output in ("fresh", "repeat"):
                        s = dict(row=row, case=case, edit=None, history=None, size=None, trial=trial,
                                 protocol="paired", arm=arm, order=order, output=output)
                        k = "slot/" + r.key(s)
                        slots[k] = dict(s, lane="serial", condition=None, slot=k[5:])
                        by_row[row].append(k)
                        register(k)
    checkpoints = [f"checkpoint-{n}" for n in (2,4,7,11)]
    for k in checkpoints:
        register(k)
    register("a5-check")
    add("shadow", 6)
    conditional = by_row["shadow"][3:]
    for k in conditional:
        del reserved[k]
        slots[k]["condition"] = "no identical import pair in A5"
    register(*conditional)
    reserved[conditional[0]]["condition"] = slots[conditional[0]]["condition"]
    add("diagnose", 12, 3)
    add("specification", 8)
    add("acceptance", 2)
    add("decision", 2)
    add("maintenance", 14)
    add("candidate", 30)
    add("certificate", 4)
    add("saturate", 4)
    add("prefix", 4)
    add("protected", 4)
    add("map", 4)
    add("counters", 4)
    add("editor", 2)
    for k in by_row["editor"]:
        slots[k].update(protocol="editor", lane="serial")
    add("physical", 9)
    add("plan", 8)
    add("binding", 4)
    add("lowering", 4)
    add("specialize", 12)
    add("normalize", 6)
    add("join", 6)
    add("pure", 15)
    add("cleanup", 12)
    add("recovery", 8)
    add("loop-cleanup", 8)
    add("active", 4)
    add("recurrence", 4)
    add("lemma", 9)
    add("transport", 8)
    add("match", 12)
    add("extract", 4)
    add("structural", 4)
    add("wand", 6)
    add("prune", 6)
    for k in by_row["prune"]:
        slots[k]["protocol"] = "ordered"
    add("views", 9)
    add("matcher-adapter", 8)
    add("operators", 4)
    add("mixed", 4)
    add("adapter", 15)
    add("refine", 4)
    add("potential", 2)
    add("composition-law", 12)
    add("algorithm", 6)
    add("controls", 6)
    for k in by_row["controls"]:
        slots[k].update(protocol="single", lane="independent")
        reserved[k]["lane"] = "independent"
    add("record-loop", 6)
    add("record-map", 4)
    add("record-reuse", 4)
    add("record-change", 2)
    for k in by_row["record-change"]:
        slots[k]["protocol"] = "ordered"
    add("tutorial-preparation", 4)
    for k in by_row["tutorial-preparation"]:
        slots[k]["protocol"] = "ordered"
    add("infer", 48)
    for i, k in enumerate(by_row["infer"]):
        slots[k]["case"] = ("stride", "series", "erase", "scan", "reverse", "checksum")[i // 8]
    add("noise", 20, 2)
    add("impact", 20, 2)
    add("stress-calls", 4)
    add("invalidation", 152)
    add("public", 22)
    add("diagnostic-test", 22)
    add("joint", 18)
    add("combine", 18)
    add("packages", 2)
    for k, arm in zip(by_row["packages"], ["source-package", "plain-lake"]):
        slots[k]["arm"] = arm
    launch_keys = ["legacy/pins", "legacy/launch-build"]
    for k in launch_keys:
        register(k)
    register("legacy/current-build")
    originals = ["legacy/" + k for k in ("translations", "tutorial", "ordinary", "central-replay",
                                          "synthetic-replay", "differential")]
    for k in originals:
        register(k)
    history_keys = ["legacy/" + s for s in (
                  "v1-build", "evaluation-controls", "v1-transfer", "v1-controls",
                  "v2-build", "v2-recheck", "v2-assisted", "v2-transfer", "v2-nested",
                  "v3-snapshot", "v3-round1-recheck", "v3-round1-assisted", "v3-nested", "v3-fresh-paired",
                  "v3-round2-recheck", "v3-round2-assisted", "v3-transfer", "v3-history-audit",
    )]
    register("registry")
    for k in history_keys:
        register(k)
    historical = ["legacy/ordinary", *history_keys, "legacy/generator-checks"]
    archive_jobs = [history_keys[0],history_keys[4]]
    inner_jobs = [k for k in history_keys if k not in [*archive_jobs, "legacy/v3-snapshot"]]
    morelegacy_keys = ["legacy/" + n for n in ("generator-checks", "proof-20261218", "proof-8731209", "proof-20261219",
              "proof-report", "frozen", "fresh", "replay-20261218", "replay-8731209", "replay-20261219",
              "replay-scalar", "replay-guard", "replay-reverse", "replay-selected", "replay-search",
              "replay-fifo", "aggregate", "fresh-replay-scalar", "fresh-replay-guard", "fresh-replay-reverse",
              "fresh-replay-selected", "fresh-replay-search", "fresh-replay-fifo", "fresh-aggregate")]
    for k in morelegacy_keys:
        register(k)
    priced = ["legacy/" + name for name in ("measurement-legacy","measurement-framework","effort","stress")]
    for k in priced:
        register(k)
    ext = ["legacy/extension-" + g for g in
           "sources orders ownership conditions exceptions collections owners contracts growth workers".split()]
    for k in ext:
        register(k)
    register("legacy/tables")
    seals = ["engine-freeze", "contract-seal", "client-seal", "transfer-publication"]
    for k in seals:
        register(k)
    add("automatic", 1)
    auto, = by_row["automatic"]
    slots[auto].update(case="stack", arm="unassisted", input="specification-only", lane="sealed", protocol="first")
    register("public-score")
    register("selection")
    add("providers", 3)
    add("combined-transfer", 1)
    add("loop-transfer", 4)
    register("first-seal")
    register("confirm/" + auto)
    add("assist", 4)
    extra_confirm = ["confirm/" + k for row in ("providers","combined-transfer","loop-transfer","assist")
                     for k in by_row[row]]
    for k in extra_confirm:
        register(k)
    assist_keys = [*by_row["assist"],"confirm/" + auto,*extra_confirm]
    register("new/public-1-sample")
    register("mode/example/fixed")
    gate_keys = ["generator-controls", "mode-freeze"]
    for k in gate_keys:
        register(k)
    closer_keys = ["fresh-open", "fresh-aggregate", "root-replays"]
    for k in closer_keys:
        register(k)
    observed = ["mode/pure/"+s for s in ("boundaries","fixed","fixed-check","fresh","fresh-check")]
    for ident in observed:
        register(ident)
    paired = "slot/additional"
    register(paired)
    slots[paired] = dict(slot="additional", row="substitution", protocol="paired", condition=None)
    by_row["substitution"].append(paired)
    gates = [dict(id="public-1-sample", policy="d" * 64)]
    ctx = dict(root=Path("/fixture"), reserved=reserved, slots=slots, by_row=by_row, reviewed=None, supplied=[],
               src=dict(commit="a" * 40), roster={}, pin="c" * 64, approval=None, lock=dict(gates=gates, snapshot="d"*64))
    ctx["src"]["files"] = {str(p): {"sha256":r.c.digest(p.read_bytes())}
                           for p in (r.BASE / "b1_direct.py", r.BASE / "b1_barrier.py",
                                     r.BASE / "warm/jobcost.py")}
    options = dict(public=["sample"], prepared={"erase": {}, "combined": {}}, registry={})
    def row(name):
        return [descriptor(reserved[k]) for k in by_row[name] if k in reserved]
    def pair(root, src, selected):
        return descriptor(reserved["slot/" + selected[0]["slot"]])
    def approved(*args):
        groups = {}
        for name in ("substitution", "composition"):
            selected = [slots[k] for k in by_row[name][:6]]
            groups[name] = (selected, pair(None, None, selected))
        return ctx["src"], groups
    def installation_jobs(root, src, slots):
        return {k: descriptor(reserved[k]) for k in ["legacy/current-build", *by_row["packages"]]}
    def public(root, src, spec, fresh):
        return dict(gates=gates, requires=[["registry", "new/public-1-sample"]],
                    jobs=dict(sample=descriptor(reserved["new/public-1-sample"])))
    def roles(slots, routes):
        result = []
        for row in ("edit", "reuse"):
            for k in by_row[row]:
                result.append(dict(key=k, row=row, wave=routes[k]["wave"], command=routes[k]["command"],
                                   directory=routes[k]["output"]))
        return result
    mocks = dict(icontrol=NS(project=lambda *args: (dict(zip(by_row["invalidation"],
                                  row("invalidation"), strict=True)), {})),
                 edit=NS(roles=roles), edit_baseline=NS(bind=lambda root, src, s: descriptor(reserved["slot/"+s["slot"]])),
                 driver_tests=NS(jobs=lambda *args: [descriptor(reserved["driver-tests"])]),
                 maint=NS(jobs=lambda root, src, slots: row("maintenance")),
                 decision=NS(jobs=lambda *args: row("decision")),
                 complete=NS(jobs=lambda root, src, slots: row("acceptance")),
                 checkpoint=NS(KEYS=checkpoints, jobs=lambda *args: [descriptor(reserved[k]) for k in checkpoints]),
                 publicroots=NS(KEYS=originals, jobs=lambda *args: [descriptor(reserved[k]) for k in originals]),
                 morelegacy=NS(KEYS=morelegacy_keys,
                     jobs=lambda *args: [descriptor(reserved[k]) for k in morelegacy_keys]),
                 history_inner=NS(KEYS=inner_jobs, jobs=lambda *args: [descriptor(reserved[k]) for k in inner_jobs]),
                 history=NS(KEYS=archive_jobs, jobs=lambda *args: [descriptor(reserved[k]) for k in archive_jobs],
                            V3="legacy/v3-snapshot", snapshot_proposal=lambda *args: descriptor(reserved["legacy/v3-snapshot"]),
                            orders=lambda: [[x,y] for x,y in zip(historical,historical[1:])]),
                 launch=NS(KEYS=launch_keys, jobs=lambda *args: [descriptor(reserved[k]) for k in launch_keys]),
                 extensions=NS(KEYS=ext, jobs=lambda *args: [descriptor(reserved[k]) for k in ext]),
                 tables=NS(KEYS=["legacy/tables"],jobs=lambda *args: [descriptor(reserved["legacy/tables"])]),
                 legacyprice=NS(KEYS=priced, jobs=lambda *args: [descriptor(reserved[k]) for k in priced]),
                 public=NS(specs=lambda src, names: names, proposal=public, routes=lambda *args: None),
                 overlap=NS(jobs=lambda root, src: row("overlap") + [descriptor(reserved["a5-check"])]),
                 shadow=NS(jobs=lambda root, src, slots: row("shadow"), routes=lambda *args: None),
                 diagnose=NS(jobs=lambda root, src, slots: row("diagnose"), routes=lambda *args: None),
                 specification=NS(jobs=lambda root, src: row("specification")),
                 modegate=NS(KEYS=gate_keys,jobs=lambda *args: [descriptor(reserved[k]) for k in gate_keys]),
                 assist=NS(jobs=lambda *args: [descriptor(reserved[k]) for k in assist_keys],
                           ids=lambda *_: assist_keys, chain=lambda *_: []),
                 modeclose=NS(KEYS=closer_keys,jobs=lambda *args: [descriptor(reserved[k]) for k in closer_keys]),
                 modes=NS(PROFILES=["pure"], keys=lambda m: observed,
                          jobs=lambda root, src: {k: descriptor(reserved[k]) for k in observed},
                          routes=lambda *args: None),
                 apps=NS(jobs=lambda *args: row("public")+row("diagnostic-test"),
                         readers=lambda src: None, build_plan=lambda *args: None, routes=lambda *args: None),
                 traversal=NS(row_keys=lambda slots: by_row["joint"] + by_row["combine"],
                              jobs=lambda *args: row("joint")+row("combine"),
                              plan=lambda *args: None, routes=lambda *args: None),
                 panel=NS(jobs=lambda *args: row("noise")+row("impact"),
                          row_keys=lambda slots: by_row["noise"]+by_row["impact"], routes=lambda *args: None),
                 stress=NS(jobs=lambda *args: row("stress-calls"), row_keys=lambda slots: by_row["stress-calls"],
                           routes=lambda *args: None),
                 certificate=NS(project=lambda *args: (dict(zip(by_row["certificate"],row("certificate"),strict=True)), {}),
                                sources=lambda slots: []),
                 saturate=NS(project=lambda *args: (dict(zip(by_row["saturate"],row("saturate"),strict=True)), {}),
                              sources=lambda slots: []),
                 prefix=NS(project=lambda *args: (dict(zip(by_row["prefix"],row("prefix"),strict=True)), {}),
                              sources=lambda slots: []),
                 protected=NS(project=lambda *args: (dict(zip(by_row["protected"],row("protected"),strict=True)), {}),
                              sources=lambda slots: []),
                 map=NS(project=lambda *args: (dict(zip(by_row["map"],row("map"),strict=True)), {}),
                              sources=lambda slots: []),
                 counters=NS(project=lambda *args: (dict(zip(by_row["counters"],row("counters"),strict=True)), {}),
                              sources=lambda slots: []),
                 editor=NS(project=lambda *args: (dict(zip(by_row["editor"],row("editor"),strict=True)), {}),
                           sources=lambda slots: []),
                 physical=NS(project=lambda *args: (dict(zip(by_row["physical"],row("physical"),strict=True)), {}),
                             sources=lambda slots: []),
                 plan=NS(project=lambda *args: (dict(zip(by_row["plan"],row("plan"),strict=True)), {}),
                         sources=lambda slots: []),
                 binding=NS(project=lambda *args: (dict(zip(by_row["binding"],row("binding"),strict=True)), {}),
                            sources=lambda slots: []),
                 lowering=NS(project=lambda *args: (dict(zip(by_row["lowering"],row("lowering"),strict=True)), {}),
                             sources=lambda slots: []),
                 pure=NS(project=lambda *args: (dict(zip(by_row["pure"],row("pure"),strict=True)), {}),
                         sources=lambda slots: []),
                 cleanup=NS(project=lambda *args: (dict(zip(by_row["cleanup"],row("cleanup"),strict=True)), {}),
                            sources=lambda slots: []),
                 recovery=NS(project=lambda *args: (dict(zip(by_row["recovery"],row("recovery"),strict=True)), {}),
                             sources=lambda slots: []),
                 loop_cleanup=NS(project=lambda *args: (dict(zip(by_row["loop-cleanup"],
                                      row("loop-cleanup"),strict=True)), {}), sources=lambda slots: []),
                 active=NS(project=lambda *args: (dict(zip(by_row["active"],row("active"),strict=True)), {}),
                              sources=lambda slots: []),
                 recurrence=NS(project=lambda *args: (dict(zip(by_row["recurrence"],row("recurrence"),strict=True)), {}),
                              sources=lambda slots: []),
                 specialize=NS(project=lambda *args: (dict(zip(by_row["specialize"],row("specialize"),strict=True)), {}),
                               sources=lambda slots: []),
                 normalize=NS(project=lambda *args: (dict(zip(by_row["normalize"],row("normalize"),strict=True)), {}),
                              sources=lambda slots: []),
                 join=NS(project=lambda *args: (dict(zip(by_row["join"],row("join"),strict=True)), {}),
                         sources=lambda slots: []),
                 lemma=NS(project=lambda *args: (dict(zip(by_row["lemma"], row("lemma"), strict=True)), {}),
                          sources=lambda slots: []),
                 transport=NS(project=lambda *args: (dict(zip(by_row["transport"],row("transport"),strict=True)), {}),
                              sources=lambda slots: []),
                 match=NS(project=lambda *args: (dict(zip(by_row["match"],row("match"),strict=True)), {}),
                          sources=lambda slots: []),
                 extract=NS(project=lambda *args: (dict(zip(by_row["extract"],row("extract"),strict=True)), {}),
                            sources=lambda slots: []),
                 structural=NS(project=lambda *args: (dict(zip(by_row["structural"],
                                 row("structural"),strict=True)), {}), sources=lambda slots: []),
                 wand=NS(project=lambda *args: (dict(zip(by_row["wand"],row("wand"),strict=True)), {}),
                         sources=lambda slots: []),
                 prune=NS(project=lambda *args: (dict(zip(by_row["prune"],row("prune"),strict=True)), {}),
                          sources=lambda slots: []),
                 views=NS(project=lambda *args: (dict(zip(by_row["views"],row("views"),strict=True)), {}),
                          sources=lambda slots: []),
                 matcher_adapter=NS(project=lambda *args: (dict(zip(by_row["matcher-adapter"],
                                      row("matcher-adapter"),strict=True)), {}), sources=lambda slots: []),
                 operators=NS(project=lambda *args: (dict(zip(by_row["operators"],row("operators"),strict=True)), {}),
                              sources=lambda slots: []),
                 mixed=NS(project=lambda *args: (dict(zip(by_row["mixed"],row("mixed"),strict=True)), {}),
                              sources=lambda slots: []),
                 adapter=NS(project=lambda *args: (dict(zip(by_row["adapter"],row("adapter"),strict=True)), {}),
                            sources=lambda slots: []),
                 refine=NS(project=lambda *args: (dict(zip(by_row["refine"],row("refine"),strict=True)), {}),
                           sources=lambda slots: []),
                 potential=NS(project=lambda *args: (dict(zip(by_row["potential"],row("potential"),strict=True)), {}),
                              sources=lambda slots: []),
                 composition_law=NS(project=lambda *args: (dict(zip(by_row["composition-law"],
                                      row("composition-law"),strict=True)), {}), sources=lambda slots: []),
                 algorithm=NS(project=lambda *args: (dict(zip(by_row["algorithm"],row("algorithm"),strict=True)), {}),
                              sources=lambda slots: []),
                 controls=NS(project=lambda *args: (dict(zip(by_row["controls"],row("controls"),strict=True)), {}),
                             sources=lambda slots: []),
                 record_loop=NS(project=lambda *args: (dict(zip(by_row["record-loop"],row("record-loop"),strict=True)), {}),
                                sources=lambda slots: []),
                 record_map=NS(project=lambda *args: (dict(zip(by_row["record-map"],row("record-map"),strict=True)), {}),
                               sources=lambda slots: []),
                 record_reuse=NS(project=lambda *args: (dict(zip(by_row["record-reuse"],row("record-reuse"),strict=True)), {}),
                                 sources=lambda slots: []),
                 record_change=NS(project=lambda *args: (dict(zip(by_row["record-change"],row("record-change"),strict=True)), {}),
                                 sources=lambda slots: []),
                 prep=NS(project=lambda *args: (dict(zip(by_row["tutorial-preparation"],
                                     row("tutorial-preparation"),strict=True)), {}), sources=lambda slots: []),
                 linked_infer=NS(project=lambda *args: (dict(zip(by_row["infer"], row("infer"), strict=True)), {}),
                                 sources=lambda slots: []),
                 infer=NS(project=lambda *args: (dict(zip(by_row["candidate"],row("candidate"),strict=True)), {}),
                          candidate_sources=lambda slots: []),
                 invoke=NS(bind=lambda root, src, seq, prep: pair(root, src, seq), routes=lambda *args: None),
                 seals=NS(SEALS=seals, jobs=lambda root, src, reserved: [descriptor(reserved[k]) for k in seals]),
                 draw=NS(jobs=lambda *args: [descriptor(reserved["selection"])]),
                 first=NS(jobs=lambda *args: [descriptor(reserved[k]) for k in
                           by_row["providers"] + by_row["combined-transfer"] + by_row["loop-transfer"] + ["first-seal"]]),
                 score=NS(SEALS=seals, NEXT="selection", jobs=lambda root, src, jobs: list(map(descriptor, jobs)),
                          score=NS(lock=NS(revision=lambda _: dict(planSha256="d"*64)))),
                 substitution=NS(bind=pair, inputs=lambda row: [], approved=approved),
                 workflow=NS(installation_jobs=installation_jobs, bind=lambda root, src, j, fresh: descriptor(j)))
    return ctx, options, mocks


def review(ctx):
    ctx["approval"] = (None,) * 6
    ctx["reviewed"], ctx["supplied"] = {}, []
    for wave, base in enumerate(ctx["reserved"].values(), 1):
        job = descriptor(base)
        ctx["supplied"].append(job)
        for i, k in enumerate(job["keys"]):
            ctx["reviewed"][k] = dict(kind="driver", output=job["output"], command=r.key(job),
                                      ordinal=i, wave=wave, stage="s" + str(wave))


class Fixture(unittest.TestCase):
    def setUp(self):
        self.ctx, self.options, self.mocks = fixture()
        for item in [patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")),
                     patch.object(r, "adapter", side_effect=lambda src, name: self.mocks[name]),
                     patch.object(r, "registry", side_effect=lambda ctx, ref: descriptor(ctx["reserved"]["registry"]))]:
            item.start()
            self.addCleanup(item.stop)

    def table(self):
        return r.reconcile(self.ctx, r.candidates(self.ctx, self.options))

    def test_proposal_and_review(self):
        a = self.table()
        self.assertFalse(a["conflicts"])
        self.assertEqual([j["owner"] for j in a["jobs"] if j["handler"] == "invalidation"],
                         self.ctx["by_row"]["invalidation"])
        self.assertEqual(a["status"], "proposal-only")
        experiments = [job for job in a["jobs"] if job["handler"] == "shadow"]
        self.assertEqual([len(job["keys"]) for job in experiments], [1, 1, 1, 3])
        self.assertEqual([k for job in experiments for k in job["keys"]], self.ctx["by_row"]["shadow"])
        self.assertEqual(set(e["handler"] for e in a["jobs"]), set(r.HANDLERS))
        self.assertEqual({k:len(e["keys"]) for e in a["jobs"] if (k:=e["handler"]) in ("invoke","composition","substitution")},
                         {"invoke":10, "composition":6, "substitution":6})
        for name in ("algorithm","record-loop"):
            role = [j for j in a["jobs"] if j["handler"]==name]
            self.assertEqual(len(role),6)
            self.assertEqual({k for j in role for k in j["keys"]},set(self.ctx["by_row"][name]))
        self.assertIn("slot/additional", a["unresolved"])
        self.assertIn("mode/example/fixed", a["unresolved"])
        mode = [j["owner"] for j in a["jobs"] if j["handler"]=="modes"]
        self.assertEqual(mode, ["mode/pure/"+s for s in
                                ("boundaries", "fixed", "fixed-check", "fresh", "fresh-check")])
        self.assertIn(dict(row="substitution", keys=1), a["unresolvedByRow"])
        self.assertFalse(any(k.startswith("confirm/") for k in a["unresolved"]))
        self.assertEqual([e["owner"] for e in a["jobs"] if e["handler"]=="assist"],self.ctx["by_row"]["assist"])
        self.assertEqual(len([e for e in a["jobs"] if e["handler"]=="confirm"]),13)
        self.assertEqual(a["reservations"], a["boundKeys"] + len(a["unresolved"]))
        review(self.ctx)
        b = self.table()
        self.assertFalse(b["conflicts"])
        self.assertEqual(b["status"], "reviewed-static")
        self.assertEqual(a["boundKeys"], b["boundKeys"])
        self.assertIn("driver-tests", [j["owner"] for j in b["jobs"]])
        self.assertFalse(b["execution"] or b["acceptance"])
        self.assertNotIn("driver-tests", b["openPrerequisites"])
        chain = ["engine-freeze", "contract-seal", "client-seal", "transfer-publication"]
        self.assertEqual([j["owner"] for j in b["jobs"] if j["handler"] == "seals"], chain)
        for k in chain:
            self.assertNotIn(k, b["openPrerequisites"])
        with patch.dict(self.ctx["reviewed"]["contract-seal"],
                        {"wave": self.ctx["reviewed"]["engine-freeze"]["wave"]}):
            rejected = self.table()
            self.assertTrue(rejected["conflicts"])
            self.assertIn("slot/automatic0", rejected["unresolved"])

    def test_single_controls(self):
        review(self.ctx)
        table = self.table()
        keys = self.ctx["by_row"]["controls"]
        actual = [job["keys"] for job in table["jobs"] if job["handler"] == "controls"]
        self.assertEqual(actual, [[k] for k in keys])
        self.assertFalse(any(x in keys and y in keys for x, y in table["requires"]))

    def test_wand_and_ordered_pruning(self):
        review(self.ctx)
        book = self.table()
        for name in ("extract", "structural", "wand", "prune"):
            ids = self.ctx["by_row"][name]
            self.assertEqual([j["keys"] for j in book["jobs"] if j["handler"] == name],
                             [[k] for k in ids])
            for a, b in zip(ids, ids[1:]):
                self.assertIn([a, b], book["requires"])

    def test_only_owner_resolution(self):
        review(self.ctx)
        def dispatch(owner):
            with patch.object(r, "context", return_value=self.ctx):
                return r.dispatch("r", "s", "p", "review", self.ctx["pin"], "root", self.options, owner)
        self.assertEqual(dispatch("slot/overlap0")["binding"]["handler"], "overlap")
        self.assertEqual(dispatch("selection")["binding"]["handler"],"selection")
        self.assertEqual(dispatch("slot/providers0")["binding"]["handler"],"first-pass")
        self.assertEqual(dispatch("first-seal")["binding"]["handler"],"first-seal")
        self.assertEqual(dispatch("slot/assist0")["binding"]["handler"],"assist")
        self.assertEqual(dispatch("confirm/slot/automatic0")["binding"]["handler"],"confirm")
        for k in ("slot/overlap1", "slot/additional", "not-a-key"):
            with self.assertRaisesRegex(ValueError, "unresolved"):
                dispatch(k)
        # Re-sign the substituted job and change the route digest too. It
        # still cannot become an approved descriptor from the local adapter.
        job = next(j for j in self.ctx["supplied"] if j["keys"] == ["public-score"])
        job["argv"] = ["other"]
        self.ctx["reviewed"]["public-score"]["command"] = r.key(job)
        self.assertTrue(self.table()["conflicts"])
        with self.assertRaisesRegex(ValueError, "conflicting"):
            dispatch("registry")

    def test_aliases(self):
        book = r.candidates(self.ctx, self.options)
        for fields, why in [(["argv", "env"], "command"), (["output"], "output")]:
            edited = copy.deepcopy(book)
            x, y = edited["entries"][:2]
            for k in fields:
                y["job"][k] = x["job"][k]
            t = r.reconcile(self.ctx, edited)
            self.assertEqual(t["conflicts"][0]["reason"], why)
            self.assertTrue(set(x["job"]["keys"] + y["job"]["keys"]) <= set(t["unresolved"]))
        book["entries"].append(book["entries"][-1])
        t = r.reconcile(self.ctx, book)
        self.assertIn("ownership", [x["reason"] for x in t["conflicts"]])

    def test_opts_and_missing(self):
        self.options.update(public=[], prepared=None, registry=None)
        result = self.table()
        self.assertEqual(set(result["missingInputs"]), {"invoke","registry","public"})
        self.assertFalse(result["conflicts"])
        self.assertIn("slot/workflow0", result["openPrerequisites"]["registry"])
        self.assertTrue({"new/public-1-sample", "slot/invoke9", "registry"} <= set(result["unresolved"]))
        self.assertIn("slot/workflow0", [e["owner"] for e in result["jobs"]])
        self.options["argv"] = ["anything"]
        with self.assertRaises(ValueError):
            self.table()

    def test_wrong_target_or_owner(self):
        review(self.ctx)
        for field, value in [("ordinal", 0), ("kind", "additional"), ("wave", -1)]:
            with patch.dict(self.ctx["reviewed"]["slot/composition3"], {field:value}):
                out = self.table()
                self.assertTrue(out["conflicts"])
                self.assertTrue(set(self.ctx["by_row"]["composition"]) <= set(out["unresolved"]))
        with patch.dict(self.ctx["reviewed"]["client-seal"], {"output":"other"}):
            self.assertTrue(self.table()["conflicts"])
        with patch.dict(self.ctx["reserved"]["slot/invoke0"], {"policy": "unreviewed"}):
            self.assertTrue(self.table()["conflicts"])

    def test_additional(self):
        review(self.ctx)
        self.ctx["reviewed"]["slot/specification1"]["kind"] = "additional"
        self.assertFalse(self.table()["conflicts"])
        self.ctx["reviewed"]["slot/overlap1"]["kind"] = "additional"
        self.assertTrue(self.table()["conflicts"])

    def test_public_monitor_inputs(self):
        for path, entry in self.ctx["src"]["files"].items():
            with self.subTest(path=path), patch.dict(entry, sha256="0"*64):
                conflict, = self.table()["conflicts"]
                self.assertEqual(conflict["family"], "public")
                self.assertIn(path, conflict["reason"])

    def test_missing_public_gate(self):
        self.ctx["lock"]["gates"] = []
        out = self.table()
        self.assertFalse(out["conflicts"])
        self.assertEqual(out["gates"][0]["id"], "public-1-sample")
        self.assertIn("public", out["missingInputs"])
        review(self.ctx)
        self.assertTrue(self.table()["conflicts"])

    def test_context(self):
        # The additional slot is NOT in plan.stages. Its ownership must
        # survive the projection onto static reservations.
        review(self.ctx)
        extra = self.ctx["supplied"][-1]
        self.ctx["reviewed"][extra["keys"][0]]["kind"] = "additional"
        lock = dict(self.ctx["lock"], plan="p", additional=[{"after":"x","job":extra}], decisions=[])
        docs = {"policy":lock, "plan":dict(stages=[dict(jobs=self.ctx["supplied"][:-1])]),
                "snapshot":dict(source=self.ctx["src"])}
        with patch.object(r, "direct"), patch.object(r, "SELF", Path(r.__file__)), patch.object(r, "source"), \
             patch.object(r.c, "read", side_effect=lambda f, h: docs[f]), \
             patch.object(r.c, "policies", return_value=(None, None, None)), \
             patch.object(r.c, "inventory", return_value=(self.ctx["slots"], {
                 k:j["keys"] for j in self.ctx["supplied"] for k in j["keys"] if len(j["keys"]) > 1})), \
             patch.object(r.c, "check", return_value={"final":list(self.ctx["reviewed"].items())}) as check:
            ctx = r.context("release", "snapshot", "policy", "pin", HERE, "plan")
            self.assertEqual(len(ctx["supplied"]), len(ctx["reserved"]))
            check.assert_called_once_with("release", "snapshot", "plan", "policy", "pin")
            self.assertEqual(ctx["reserved"], self.ctx["reserved"])
            self.assertEqual(ctx["supplied"][-1], extra)

    def test_open_groups(self):
        self.mocks["specification"].jobs = lambda root, src: []
        self.mocks["overlap"].jobs = lambda root, src: []
        self.mocks["substitution"].inputs = lambda row: (_ for _ in ()).throw(ValueError("stale source"))
        out = self.table()
        self.assertEqual([x["family"] for x in out["conflicts"]], ["overlap", "specification", "comparisons"])
        self.assertEqual(sum(len(x["keys"]) for x in out["jobs"]), out["boundKeys"])
        self.assertTrue(set(self.ctx["by_row"]["substitution"]) <= set(out["unresolved"]))


class Signatures(unittest.TestCase):
    def test_edit_and_joins(self):
        ctx, options, mocks = fixture()
        pins = defaultdict(lambda: {"sha256":"0"*64}, ctx["src"]["files"])
        for name in ("edit", "edit_baseline", "edit_join", "edit_review"):
            path = r.BASE / ("b1_" + name + ".py")
            pins[str(path)] = {"sha256":r.c.digest(path.read_bytes())}
        ctx["src"]["files"] = pins
        root = HERE if not HERE.is_relative_to(r.ROOT) else None
        with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")), \
             tempfile.TemporaryDirectory(dir=root) as tmp:
            ctx["root"] = run = Path(tmp) / "run"
            joins = run.with_name("joins")
            run.mkdir()
            joins.mkdir()
            options["joins"] = str(joins)
            for name in ("edit", "edit_baseline", "edit_join", "edit_review"):
                mocks[name] = r.adapter(ctx["src"], name)
            base, audit = mocks["edit_baseline"], mocks["edit_join"]
            # Keep real role identities, binding code, argv, environment and
            # authorization derivation. Simulate the rest of the source map.
            with patch.object(base, "sources", return_value=[]), patch.object(audit, "sources", return_value=[]), \
                 patch.object(base.arm, "digest", side_effect=lambda f: pins[str(f.relative_to(r.ROOT))]["sha256"]), \
                 patch.object(r, "adapter", side_effect=lambda src, name: mocks[name]), \
                 patch.object(r, "context", return_value=ctx), \
                 patch.object(r, "registry", side_effect=lambda ctx, ref: descriptor(ctx["reserved"]["registry"])):
                commands = {}
                for k in ctx["by_row"]["edit"] + ctx["by_row"]["reuse"]:
                    slot = ctx["slots"][k]
                    job = base.bind(run, ctx["src"], slot)
                    self.assertEqual(job["argv"][2:4], [base.SELF,"slot"])
                    ctx["reserved"][k] = {n:job[n] for n in r.FIELDS.split()}
                    commands[k] = job
                proposed = r.resolve(None, None, None, None, run, options)
                self.assertEqual(proposed["semantic"]["status"], "requires-reviewed-roles")
                self.assertEqual(sum(x["handler"] == "edit" for x in proposed["jobs"]), 100)
                review(ctx)
                for i, job in enumerate(ctx["supplied"]):
                    if (k:=job["keys"][0]) in commands:
                        ctx["supplied"][i] = commands[k]
                        ctx["reviewed"][k]["command"] = r.key(commands[k])
                args = ("release","snapshot","plan","review",ctx["pin"],run,options)
                proposed = r.resolve(None, None, None, None, run, options, "plan")
                self.assertFalse(proposed["conflicts"])
                policy = proposed["semantic"]["policy"]
                self.assertEqual(len(policy["groups"]), 20)
                self.assertEqual([len(g["keys"]) for g in policy["groups"]], [6]*10+[4]*10)
                self.assertEqual(set(k for g in policy["groups"] for k in g["keys"]), set(commands))
                self.assertLess(policy["afterWave"], policy["checkpoint11"])
                pin = r.key(policy)
                bound = r.dispatch_join(*args, 1, pin)
                self.assertEqual(bound["binding"], policy["groups"][1])
                with self.assertRaisesRegex(ValueError, "authorization"):
                    r.dispatch_join(*args, 1, "f"*64)
                with patch.dict(ctx, {"pin":"0"*64}), self.assertRaisesRegex(ValueError, "authorization"):
                    r.dispatch_join(*args, 1, pin)
                with patch.dict(options, {"joins":str(run)}), self.assertRaisesRegex(ValueError, "sibling"):
                    r.dispatch_join(*args, 1, pin)
                with patch.dict(ctx["reviewed"]["checkpoint-11"], {"wave":1}), self.assertRaises(ValueError):
                    r.dispatch_join(*args, 1, pin)
                self.assertFalse(list(run.iterdir()) or list(joins.iterdir()))

    def test_registry(self):
        ctx, _, _ = fixture()
        temp = HERE if not HERE.is_relative_to(r.ROOT) else None
        with tempfile.TemporaryDirectory(dir=temp) as directory, \
             patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")):
            ctx["root"] = Path(directory)
            for m in ("current_build", "registry"):
                p = r.BASE / ("b1_" + m + ".py")
                ctx["src"].setdefault("files", {})[str(p)] = {"sha256":r.c.digest(p.read_bytes())}
            f = ctx["root"] / "expected"
            f.write_bytes(b"{}\n")
            ref = dict(path=str(f), sha256=r.c.digest(f.read_bytes()))
            # Syntax and transport of an independent pin only. A separate
            # b1_registry.stage checks actual registry semantics.
            job = r.registry(ctx, ref)
            self.assertEqual(job["argv"][-4:], ["--plan-sha256", "d"*64, "--expected-sha256", ref["sha256"]])
            self.assertEqual(job["keys"], ["registry"])
            f.write_bytes(b"[]\n")
            with self.assertRaisesRegex(ValueError, "expectation"):
                r.registry(ctx, ref)

    def test_adapter_import_signatures(self):
        # Import the current local readers only. No proposal or actual review.
        counts = dict(overlap={"jobs":2}, specification={"jobs":2}, invoke={"bind":4,"routes":3},
                      modes={"jobs":2,"routes":2,"keys":1,"produce":11,"check":8},
                      modegate={"jobs":3,"dispatch":6,"after_build":7,"supervisor":7,"check":6},
                      assist={"jobs":4,"ids":1,"chain":1},
                      modeclose={"jobs":3,"dispatch":6,"request":7,"supervisor":8,"check":7},
                      substitution={"inputs":1,"bind":3,"approved":6}, edit={"roles":2}, edit_baseline={"bind":3},
                      edit_join={"bind":4}, seals={"jobs":3, "produce":9, "check":7},
                      draw={"jobs":3,"dispatch":7,"check":8,"require_dependency":3,"verify_role":4},
                      first={"jobs":4,"preflight":5,"prepare":7,"check":10,"check_held":6,"seal":9,"require_seal":2},
                      score={"jobs":3}, infer={"project":4, "candidate_sources":1},
                      shadow={"jobs":3, "routes":2},
                      pure={"project":4, "sources":1},
                      cleanup={"project":4, "sources":1},
                      recovery={"project":4, "sources":1}, loop_cleanup={"project":4, "sources":1},
                      active={"project":4, "sources":1}, recurrence={"project":4, "sources":1},
                      certificate={"project":4, "sources":1},
                      saturate={"project":4, "sources":1},
                      prefix={"project":4, "sources":1},
                      protected={"project":4, "sources":1},
                      map={"project":4, "sources":1}, counters={"project":4, "sources":1},
                      editor={"project":4, "sources":1, "run":2, "checked_observation":5},
                      physical={"project":4,"sources":1}, plan={"project":4,"sources":1},
                      binding={"project":4,"sources":1}, lowering={"project":4,"sources":1},
                      specialize={"project":4, "sources":1},
                      normalize={"project":4, "sources":1}, join={"project":4, "sources":1},
                      linked_infer={"project":4, "sources":1}, lemma={"project":4, "sources":1},
                      transport={"project":4, "sources":1},
                      match={"project":4, "sources":1},
                      extract={"project":4, "sources":1}, structural={"project":4, "sources":1},
                      wand={"project":4, "sources":1}, prune={"project":4, "sources":1},
                      views={"project":4, "sources":1}, matcher_adapter={"project":4, "sources":1},
                      operators={"project":4, "sources":1}, mixed={"project":4, "sources":1},
                      adapter={"project":4, "sources":1},
                      refine={"project":4, "sources":1}, potential={"project":4, "sources":1},
                      composition_law={"project":4, "sources":1},
                      controls={"project":4, "sources":1, "produce":7, "check":6},
                      algorithm={"project":4, "sources":1}, record_loop={"project":4, "sources":1},
                      record_map={"project":4, "sources":1}, record_reuse={"project":4, "sources":1},
                      record_change={"project":4, "sources":1},
                      prep={"project":4, "sources":1},
                      apps={"jobs":3, "readers":1, "build_plan":3, "routes":3},
                      traversal={"jobs":3, "routes":3, "row_keys":1, "plan":2},
                      panel={"jobs":3, "routes":3, "row_keys":1},
                      stress={"jobs":3, "routes":3, "row_keys":1},
                      icontrol={"project":4, "sources":0, "produce":10, "check":8},
                      workflow={"installation_jobs":3,"bind":4}, public={"specs":2,"proposal":4,"routes":3},
                      driver_tests={"jobs":3, "dispatch":3, "check":5},
                      maint={"jobs":3, "prepare":8, "recipe":3, "check":12, "paired":2},
                      decision={"jobs":4, "prepare":7, "check":9},
                      complete={"jobs":3, "dispatch":3, "check":4, "delivery":2},
                      checkpoint={"jobs":4, "dispatch":4, "check":5},
                      publicroots={"jobs":3, "steps":2, "check":6},
                      morelegacy={"jobs":3,"dispatch":7,"supervisor":8,"check":7},
                      history_inner={"jobs":3,"dispatch":6,"requests":7,"supervisor":8,"check":7},
                      history={"jobs":3,"orders":0,"snapshot_proposal":3,"dispatch":6,"supervisor":7,"check":6},
                      launch={"jobs":3,"dispatch":7,"supervisor":8,"check":7,"barrier":3},
                      extensions={"jobs":3,"dispatch":7,"supervisor":8,"check":7},
                      tables={"jobs":3,"dispatch":6,"render":7,"supervisor":7,"check":6},
                      legacyprice={"jobs":3,"dispatch":7,"supervisor":8,"check":7},
                      registry={"decode":1}, current_build={"environment":0})
        src = {"files": {}}
        with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")):
            for name, attrs in counts.items():
                f = r.BASE / ("b1_" + name + ".py")
                src["files"][str(f)] = dict(sha256=r.c.digest(f.read_bytes()))
                obj = r.adapter(src, name)
                for label, n in attrs.items():
                    inspect.signature(getattr(obj, label)).bind(*([None] * n))


if __name__ == "__main__":
    unittest.main()
