"""Static command table for public B1 adapters. Never executes a descriptor.

The supervisor, external review and source roster are trusted separately. A
matching command identifies its handler. It says nothing about its execution.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import importlib
import re
import sys

BASE = Path("verification/deterministic")
ROOT = Path.cwd()
SELF = BASE / "b1_resolver.py"
sys.path.insert(0, str(ROOT / BASE))
import b1_coverage as c
from b1_coverage import need, key, fields

SCHEMA = "theseus.b1-resolver/1"
FIELDS = "keys revision lane condition policy"
SERIES = ("diagnose", "overlap", "specification", "edit", "reuse", "invoke", "substitution", "composition", "automatic", "packages", "workflow")
# Tags select controller protocols, never generic execution of the anchor argv.
# The named readers still require separately authenticated observations.
HANDLERS = {
    "panel": ("b1_panel.produce", "b1_panel.check"),
    "diagnose": ("b1_diagnose.produce", "b1_diagnose.check"),
    "driver-tests": ("b1_driver_tests.dispatch", "b1_driver_tests.check"),
    "maintenance": ("b1_maint.prepare", "b1_maint.check"),
    "decision": ("b1_decision.prepare", "b1_decision.check"),
    "complete": ("b1_complete.dispatch", "b1_complete.check"),
    "checkpoint": ("b1_checkpoint.dispatch", "b1_checkpoint.check"),
    "legacy-public": ("b1_publicroots.steps", "b1_publicroots.check"),
    "public": ("b1_direct.produce", "b1_public.check"),
    "stress": ("b1_stress.produce", "b1_stress.check"),
    "invalidation": ("b1_icontrol.produce", "b1_icontrol.check"),
    "candidate": ("b1_infer.produce", "b1_infer.check"),
    "linked-infer": ("b1_linked_infer.produce", "b1_linked_infer.check"),
    "certificate": ("b1_certificate.produce", "b1_certificate.check"),
    "saturate": ("b1_saturate.produce", "b1_saturate.check"),
    "prefix": ("b1_prefix.produce", "b1_prefix.check"),
    "protected": ("b1_protected.produce", "b1_protected.check"),
    "map": ("b1_map.produce", "b1_map.check"),
    "counters": ("b1_counters.produce", "b1_counters.check"),
    "editor": ("b1_editor.run", "b1_editor.checked_observation"),
    "physical": ("b1_physical.produce", "b1_physical.check"),
    "plan": ("b1_plan.produce", "b1_plan.check"),
    "binding": ("b1_binding.produce", "b1_binding.check"),
    "lowering": ("b1_lowering.produce", "b1_lowering.check"),
    "specialize": ("b1_specialize.produce", "b1_specialize.check"),
    "normalize": ("b1_normalize.produce", "b1_normalize.check"),
    "join": ("b1_join.produce", "b1_join.check"),
    "pure": ("b1_pure.produce", "b1_pure.check"),
    "cleanup": ("b1_cleanup.produce", "b1_cleanup.check"),
    "recovery": ("b1_recovery.produce", "b1_recovery.check"),
    "loop-cleanup": ("b1_loop_cleanup.produce", "b1_loop_cleanup.check"),
    "active": ("b1_active.produce", "b1_active.check"),
    "recurrence": ("b1_recurrence.produce", "b1_recurrence.check"),
    "lemma": ("b1_lemma.produce", "b1_lemma.check"),
    "transport": ("b1_transport.produce", "b1_transport.check"),
    "match": ("b1_match.produce", "b1_match.check"),
    "extract": ("b1_extract.produce", "b1_extract.check"),
    "structural": ("b1_structural.produce", "b1_structural.check"),
    "wand": ("b1_wand.produce", "b1_wand.check"),
    "prune": ("b1_prune.produce", "b1_prune.check"),
    "views": ("b1_views.produce", "b1_views.check"),
    "matcher-adapter": ("b1_matcher_adapter.produce", "b1_matcher_adapter.check"),
    "operators": ("b1_operators.produce", "b1_operators.check"),
    "mixed": ("b1_mixed.produce", "b1_mixed.check"),
    "adapter": ("b1_adapter.produce", "b1_adapter.check"),
    "refine": ("b1_refine.produce", "b1_refine.check"),
    "potential": ("b1_potential.produce", "b1_potential.check"),
    "composition-law": ("b1_composition_law.produce", "b1_composition_law.check"),
    "algorithm": ("b1_algorithm.produce", "b1_algorithm.check"),
    "controls": ("b1_controls.produce", "b1_controls.check"),
    "record-loop": ("b1_record_loop.produce", "b1_record_loop.check"),
    "record-map": ("b1_record_map.produce", "b1_record_map.check"),
    "record-reuse": ("b1_record_reuse.produce", "b1_record_reuse.check"),
    "record-change": ("b1_record_change.produce", "b1_record_change.check"),
    "tutorial-preparation": ("b1_prep.produce", "b1_prep.check"),
    "traversal": ("b1_traversal.produce", "b1_traversal.check"),
    "applications": ("b1_apps.produce", "b1_apps.check"),
    "seals": ("b1_seals.produce", "b1_seals.check"),
    "score": ("score supervisor", "b1_score.check"),
    "selection": ("b1_draw.dispatch", "b1_draw.check"),
    "first-pass": ("b1_first.prepare", "b1_first.check"),
    "first-seal": ("b1_first.check_held", "b1_first.seal"),
    "invoke": ("b1_invoke.produce", "b1_invoke.check"),
    "edit": ("b1_edit_baseline.run", "b1_edit_baseline.checked_observation"),
    "specification": ("b1_specification.produce", "b1_specification.check"),
    "modes": ("b1_modes.produce", "b1_modes.check"),
    "modegate": ("b1_modegate.dispatch", "b1_modegate.check"),
    "assist": ("b1_assist.Session.open", "b1_assist.Session.check"),
    "confirm": ("b1_assist.Session.open", "b1_assist.Session.check"),
    "modeclose": ("b1_modeclose.dispatch", "b1_modeclose.check"),
    "overlap": ("b1_overlap.produce", "b1_overlap.check"),
    "shadow": ("b1_shadow.produce", "b1_shadow.check"),
    "legacy-generated": ("b1_morelegacy.dispatch", "b1_morelegacy.check"),
    "legacy-launch": ("b1_launch.dispatch", "b1_launch.check"),
    "legacy-history-inner": ("b1_history_inner.dispatch", "b1_history_inner.check"),
    "legacy-v3-view": ("b1_history.dispatch", "b1_history.check"),
    "legacy-history": ("b1_history.dispatch", "b1_history.check"),
    "legacy-priced": ("b1_legacyprice.dispatch", "b1_legacyprice.check"),
    "legacy-extensions": ("b1_extensions.dispatch", "b1_extensions.check"),
    "legacy-tables": ("b1_tables.dispatch", "b1_tables.check"),
    "current": ("b1_current_build.steps", "b1_current_build.check"),
    "registry": ("registry supervisor", "b1_registry.stage with receipt pin"),
    "source-package": ("b1_consumers.produce", "b1_packages.check_source"),
    "plain-lake": ("b1_consumers.produce", "b1_plain.check_plain"),
    "workflow": ("workflow supervisor", "b1_workflow.check"),
    "substitution": ("b1_substitution.produce", "b1_substitution.check"),
    "composition": ("b1_substitution.produce", "b1_substitution.check"),
}


def same(a, b, what):
    need(c.encode(a) == c.encode(b), "different " + what)


def direct(path):
    need(path.is_absolute() and path == path.resolve(strict=True) and not path.is_relative_to(ROOT)
         and not set(":\r\n\\").intersection(str(path)), "canonical external path")
    return path


def source(src, local):
    f = ROOT / local
    need(f.is_file() and f.resolve(strict=True) == f and f.is_relative_to(ROOT), "indirect adapter input")
    same(c.digest(f.read_bytes()), src["files"][str(local)]["sha256"], str(local))


def adapter(src, name):
    # Names below are fixed in code. No use of a path or import from a submitted stage.
    f = BASE / ("b1_" + name + ".py")
    source(src, f)
    paths = sys.path[:]
    try:
        sys.path.insert(0, str(ROOT / BASE))
        m = importlib.import_module("b1_" + name)
    finally:
        sys.path[:] = paths
    need(Path(m.__file__).resolve() == ROOT / f, "shadowed adapter " + name)
    return m


def context(release, snapshot, policy, pin, root, plan=None):
    """First reconcile the entire supplied plan, including additional commands."""
    need(root.is_dir() and sys.flags.isolated and sys.dont_write_bytecode, "existing root and python3 -IB")
    need(Path(c.__file__).resolve() == ROOT / BASE / "b1_coverage.py", "coverage reader")
    direct(root)
    lock = c.read(policy, pin)
    reviewed, supplied, approval = None, [], None
    if plan is None:
        reservations = c.reservations(release, snapshot, policy, pin)
        jobs = reservations["jobs"]
    else:
        approval = (release, snapshot, plan, policy, pin, root)
        reviewed = dict(c.check(*approval[:-1])["final"])
        program = c.read(plan, lock["plan"])
        supplied = [j for stage in program["stages"] for j in stage["jobs"]]
        supplied.extend(x["job"] for x in lock["additional"])
        # These fields were reconstructed and checked by coverage.reconcile.
        # Never take argv, env, output or a handler choice from a submitted job.
        jobs = [{k: j[k] for k in FIELDS.split()} for j in supplied]
    roster = c.read(snapshot, lock["snapshot"])
    src = roster["source"]
    need(Path(__file__).resolve() == ROOT / SELF, "install reviewed resolver at " + str(SELF))
    source(src, SELF)
    _, matrix, panel = c.policies()
    slots, groups = c.inventory(matrix, panel, lock["decisions"])
    # Derive protocol order from the matrix, including promoted package trials.
    by_row = {r: [k for k, slot in slots.items() if slot["row"] == r] for r in SERIES}
    reserved = {}
    for j in jobs:
        first = j["keys"][0]
        need(first not in reserved and j["keys"] == groups.get(first, [first]), "reservation owner")
        reserved[first] = j
    return dict(root=root, src=src, roster=roster, lock=lock, pin=pin, approval=approval, reserved=reserved, slots=slots,
                by_row=by_row, reviewed=reviewed, supplied=supplied)


def registry(ctx, ref):
    """Bind independently supplied expectation bytes, never a pin mined from plan.argv."""
    fields(ref, "path sha256")
    src, root = ctx["src"], ctx["root"]
    reg, current = adapter(src, "registry"), adapter(src, "current_build")
    p = direct(Path(ref["path"]))
    need(not p.is_relative_to(root / "registry") and p.is_file() and p.stat().st_nlink == 1 and p.stat().st_size <= reg.LIMIT,
         "independent registry expectation")
    raw = p.read_bytes()
    same(c.digest(raw), ref["sha256"], "registry expectation")
    reg.decode(raw)  # only the syntax gate. No Git, object check or registry execution.
    argv = [sys.executable, "-IB", reg.SELF, "run", str(root / "registry"), str(p),
            "--plan-sha256", ctx["lock"]["snapshot"], "--expected-sha256", ref["sha256"]]
    return dict(ctx["reserved"]["registry"], output="registry", argv=argv, env=current.environment())


def candidates(ctx, options):
    """Missing independent parameters leave the corresponding reservations open."""
    fields(dict({"joins": None}, **options), "public prepared registry joins")
    root, src, lock = ctx["root"], ctx["src"], ctx["lock"]
    by_row, slots, reserved = ctx["by_row"], ctx["slots"], ctx["reserved"]
    actual, approval = ctx["reviewed"], ctx["approval"]
    out = dict(entries=[], requires=[], missing={}, gates=[], errors=[])

    def add(handler, jobs, order):
        same([k for j in jobs for k in j["keys"]], order, handler + " scope")
        for index, job in enumerate(jobs):
            out["entries"].append(dict(handler=handler, index=index, job=job))

    def collect(label, fn):
        start = len(out["entries"])
        try:
            fn()
        except (KeyError, TypeError, IndexError, ValueError, OSError, ImportError) as exc:
            # Never silently discard an incompatible reviewed binding.
            del out["entries"][start:]
            out["errors"].append(dict(family=label, reason=str(exc)))

    def public():
        names = options["public"]
        need(isinstance(names, list), "public selection")
        if not names:
            out["missing"]["public"] = "no independently selected extra public gates"
            return
        a = adapter(src, "public")
        for file in ("b1_direct.py", "b1_barrier.py", "warm/jobcost.py"):
            source(src, BASE / file)
        spec = a.proposal(root, src, a.specs(src, names), fresh=False)
        out["gates"] = spec["gates"]
        out["requires"].extend(spec["requires"])
        gates = [g for g in lock["gates"] if g["id"].startswith("public-")]
        if not gates and actual is None:
            out["missing"]["public"] = "add the proposed gates to the independently pinned scope"
            return
        same(gates, spec["gates"], "public gates")
        if actual is not None:
            a.routes(spec, lock, actual)
        add("public", list(spec["jobs"].values()), ["new/" + g["id"] for g in spec["gates"]])

    def seals():
        a = adapter(src, "seals")
        add("seals", a.jobs(root, src, reserved), list(a.SEALS))

    def drawing():
        a = adapter(src, "draw")
        add("selection", a.jobs(root, src, reserved), ["selection"])

    def first_passes():
        a = adapter(src, "first")
        series = [k for k, s in slots.items() if s["row"] in ("providers", "combined-transfer", "loop-transfer")]
        jobs = a.jobs(root, src, reserved, slots)
        add("first-pass", jobs[:-1], series)
        add("first-seal", jobs[-1:], ["first-seal"])

    def score():
        a = adapter(src, "score")
        auto, = by_row["automatic"]
        same(a.score.lock.revision(ctx["roster"])["planSha256"], lock["snapshot"], "first attempt snapshot")
        order = [auto, "public-score"]
        same([slots[auto][f] for f in ("case", "arm", "input", "lane", "protocol")],
             ["stack", "unassisted", "specification-only", "sealed", "first"], "first public attempt")
        if actual is not None:
            chain = [*a.SEALS, *order, a.NEXT]
            last = 0
            for k in chain:
                route = actual[k]
                need(route["kind"] == "driver" and route["ordinal"] == 0 and route["wave"] > last,
                     "score prerequisite " + k)
                if k in a.SEALS:
                    same(route["output"], k, "seal output")
                last = route["wave"]
        add("score", a.jobs(root, src, [reserved[k] for k in order]), order)

    def invoke():
        if options["prepared"] is None:
            out["missing"]["invoke"] = "erase and combined overlay descriptors required"
            return
        a = adapter(src, "invoke")
        seq = [slots[k] for k in by_row["invoke"]]
        job = a.bind(root, src, seq[:10], options["prepared"])
        if actual is not None:
            a.routes(seq, job, actual)
        add("invoke", [job], by_row["invoke"][:10])

    def panel():
        a = adapter(src, "panel")
        jobs = a.jobs(root, src, slots)
        if actual is not None:
            a.routes(slots, jobs, actual)
        add("panel", jobs, a.row_keys(slots))

    def stress():
        a = adapter(src, "stress")
        jobs = a.jobs(root, src, slots)
        ids = a.row_keys(slots)
        if actual is not None:
            a.routes(slots, jobs, actual)
        add("stress", jobs, ids)
        out["requires"].extend([x, y] for x, y in zip(ids, ids[1:]))

    def invalidation():
        ids = [k for k, s in slots.items() if s["row"] == "invalidation"]
        jobs, _ = adapter(src, "icontrol").project(root, src, slots, actual)
        same(list(jobs), ids, "invalidation keys")
        add("invalidation", list(jobs.values()), ids)
        out["requires"].extend([x, y] for x, y in zip(ids, ids[1:]))

    def proposals():
        a = adapter(src, "infer")
        ids = [k for k,s in slots.items() if s["row"] == "candidate" and s["protocol"] == "compare"]
        jobs, _ = a.project(root, src, slots, actual)
        same(list(jobs), ids, "base candidate keys")
        for path in a.candidate_sources([slots[k] for k in ids]):
            source(src, path)
        add("candidate", list(jobs.values()), ids)

    def projections(handler, module, row, cases=None, protocol="compare"):
        a = adapter(src, module)
        ids = [k for k, s in slots.items() if s["row"] == row and s["protocol"] == protocol
               and (cases is None or s["case"] in cases)]
        jobs, _ = a.project(root, src, slots, actual)
        same(list(jobs), ids, handler + " keys")
        for path in a.sources([slots[k] for k in ids]):
            source(src, path)
        add(handler, list(jobs.values()), ids)
        out["requires"].extend([x, y] for x, y in zip(ids, ids[1:]))

    def certificate():
        projections("certificate", "certificate", "certificate")

    def trace_saturate():
        projections("saturate", "saturate", "saturate")

    def trace_prefix():
        projections("prefix", "prefix", "prefix")

    def trace_protected():
        projections("protected", "protected", "protected")

    def map_headers():
        projections("map", "map", "map")

    def trace_counters():
        projections("counters", "counters", "counters")

    def editor():
        projections("editor", "editor", "editor", protocol="editor")

    def physical():
        projections("physical", "physical", "physical")

    def reconstruct():
        projections("plan", "plan", "plan")

    def binding():
        projections("binding", "binding", "binding")

    def lowering():
        projections("lowering", "lowering", "lowering")

    def specialize():
        projections("specialize", "specialize", "specialize")

    def normalize():
        projections("normalize", "normalize", "normalize")

    def proof_join():
        projections("join", "join", "join")

    def linked_inference():
        projections("linked-infer", "linked_infer", "infer")

    def pure():
        projections("pure", "pure", "pure")

    def cleanup():
        projections("cleanup", "cleanup", "cleanup")

    def recovery():
        projections("recovery", "recovery", "recovery")

    def loop_cleanup():
        projections("loop-cleanup", "loop_cleanup", "loop-cleanup")

    def active():
        projections("active", "active", "active")

    def recurrence():
        projections("recurrence", "recurrence", "recurrence")

    def lemma():
        projections("lemma", "lemma", "lemma")

    def transport():
        projections("transport", "transport", "transport")

    def matching():
        projections("match", "match", "match")

    def extract():
        projections("extract", "extract", "extract")

    def structural():
        projections("structural", "structural", "structural")

    def wand():
        projections("wand", "wand", "wand")

    def prune():
        projections("prune", "prune", "prune", protocol="ordered")

    def views():
        projections("views", "views", "views")

    def matcher_adapter():
        projections("matcher-adapter", "matcher_adapter", "matcher-adapter")

    def operators():
        projections("operators", "operators", "operators")

    def mixed():
        projections("mixed", "mixed", "mixed")

    def adapting():
        projections("adapter", "adapter", "adapter")

    def refinement():
        projections("refine", "refine", "refine")

    def potential():
        projections("potential", "potential", "potential")

    def lifetime():
        projections("composition-law", "composition_law", "composition-law")

    def algorithm():
        projections("algorithm", "algorithm", "algorithm")

    def controls():
        # Single reservations can share a wave. The independent schedule
        # checker orders each of the six before checkpoint 2.
        a = adapter(src, "controls")
        ids = [k for k, s in slots.items() if s["row"] == "controls" and s["protocol"] == "single"]
        jobs, missing = a.project(root, src, slots, actual)
        same((list(jobs), missing), (ids, {}), "public controls")
        for path in a.sources([slots[k] for k in ids]):
            source(src, path)
        add("controls", list(jobs.values()), ids)

    def record_loop():
        projections("record-loop", "record_loop", "record-loop")

    def record_map():
        projections("record-map", "record_map", "record-map")

    def record_reuse():
        projections("record-reuse", "record_reuse", "record-reuse")

    def record_change():
        projections("record-change", "record_change", "record-change", protocol="ordered")

    def tutorial_preparation():
        projections("tutorial-preparation", "prep", "tutorial-preparation", protocol="ordered")

    def diagnose():
        a = adapter(src, "diagnose")
        commands = a.jobs(root, src, slots)
        if actual is not None:
            a.routes(commands, actual)
        add("diagnose", commands, by_row["diagnose"])

    def applications():
        a = adapter(src, "apps")
        ids = [k for k, s in slots.items() if s["row"] in ("public", "diagnostic-test")]
        jobs = a.jobs(root, src, slots)
        readers = a.readers(src)
        for k in ids:
            a.build_plan(src, slots[k], readers)
        if actual is not None:
            a.routes(slots, jobs, actual)
        add("applications", jobs, ids)
        ordered = [k for k in ids if slots[k]["row"] == "diagnostic-test"]
        out["requires"].extend([x, y] for x, y in zip(ordered, ordered[1:]))

    def traversal():
        a = adapter(src, "traversal")
        ids = a.row_keys(slots)
        jobs = a.jobs(root, src, slots)
        for k in ids:
            a.plan(src, slots[k])
        if actual is not None:
            a.routes(slots, jobs, actual)
        add("traversal", jobs, ids)
        for row in ("joint", "combine"):
            order = [k for k in ids if slots[k]["row"] == row]
            out["requires"].extend([x, y] for x, y in zip(order, order[1:]))

    def pairs():
        a = adapter(src, "substitution")
        if approval:
            reviewed_src, groups = a.approved(*approval)
            same(reviewed_src, src, "comparison snapshot")
            same(sorted(groups), ["composition", "substitution"], "comparison rows")
        for name in ("substitution", "composition"):
            for f in a.inputs(name):
                source(src, f)
            ids = by_row[name][:6]
            selected = [slots[k] for k in ids]
            if approval:
                checked, job = groups[name]
                same(checked, selected, "comparison keys")
            else:
                job = a.bind(root, src, selected)
            add(name, [job], ids)

    def edits():
        reducer, base = adapter(src, "edit"), adapter(src, "edit_baseline")
        ids = by_row["edit"] + by_row["reuse"]
        need([len(by_row[n]) for n in ("edit", "reuse")] == [60, 40], "incomplete edit rows")
        if actual is not None:
            # Each role is intrinsic to the reviewed arm order, and carries
            # the digest of this review only after approval.
            roles = [dict(r, review=ctx["pin"]) for r in reducer.roles(slots, actual)]
            same(sorted(r["key"] for r in roles), sorted(ids), "edit owner keys")
            ids = [r["key"] for r in roles]
            need(roles[-1]["wave"] < actual["checkpoint-11"]["wave"], "edit checkpoint")
            out["roles"] = roles
        jobs = [base.bind(root, src, slots[k]) for k in ids]
        if actual is not None:
            for r, job in zip(roles, jobs, strict=True):
                same([r["command"], r["directory"]], [key(job), job["output"]], "edit baseline command")
        add("edit", jobs, ids)

    def morelegacy():
        a = adapter(src, "morelegacy")
        add("legacy-generated", a.jobs(root, src, reserved), a.KEYS)

    def legacy_launch():
        a = adapter(src, "launch")
        add("legacy-launch", a.jobs(root, src, reserved), a.KEYS)
        stages = [*a.KEYS, "legacy/current-build"]
        out["requires"].extend([x, y] for x, y in zip(stages, stages[1:]))

    def legacy_history():
        a = adapter(src, "history")
        add("legacy-history", a.jobs(root, src, reserved), a.KEYS)
        out["requires"].extend(a.orders())

    def legacy_history_inner():
        a = adapter(src, "history_inner")
        add("legacy-history-inner", a.jobs(root, src, reserved), a.KEYS)

    def archived_snapshot():
        a = adapter(src, "history")
        add("legacy-v3-view", [a.snapshot_proposal(root, src, reserved)], [a.V3])
        out["requires"].append(["registry", a.V3])

    def legacyprice():
        a = adapter(src, "legacyprice")
        add("legacy-priced", a.jobs(root, src, reserved), a.KEYS)

    def extensions():
        a = adapter(src, "extensions")
        add("legacy-extensions", a.jobs(root, src, reserved), a.KEYS)

    def tables():
        a = adapter(src, "tables")
        add("legacy-tables", a.jobs(root, src, reserved), a.KEYS)

    def installations():
        a = adapter(src, "workflow")
        jobs = a.installation_jobs(root, src, slots)
        same(list(jobs), ["legacy/current-build", *by_row["packages"]], "installation order")
        for k, job in jobs.items():
            arm = "current" if k == "legacy/current-build" else slots[k]["arm"]
            need(arm in ("current", "source-package", "plain-lake"), "installation arm")
            add(arm, [job], [k])

    def driver_tests():
        a = adapter(src, "driver_tests")
        add("driver-tests", a.jobs(root, src, reserved), ["driver-tests"])

    def maintenance():
        a = adapter(src, "maint")
        keys = [k for k, s in slots.items() if s["row"] == "maintenance" and s["protocol"] == "compare"]
        add("maintenance", a.jobs(root, src, slots), keys)

    def decisions():
        keys = [k for k, slot in slots.items() if slot["row"] == "decision"]
        add("decision", adapter(src, "decision").jobs(root, src, reserved, slots), keys)
        out["requires"].append(keys)

    def delivery():
        keys = [k for k, slot in slots.items() if slot["row"] == "acceptance"]
        add("complete", adapter(src, "complete").jobs(root, src, slots), keys)

    def checkpoints():
        a = adapter(src, "checkpoint")
        add("checkpoint", a.jobs(root, src, reserved, lock.get("decisions", [])), a.KEYS)

    def legacy_public():
        a = adapter(src, "publicroots")
        add("legacy-public", a.jobs(root, src, reserved), a.KEYS)

    def reg():
        if options["registry"] is None:
            out["missing"]["registry"] = "independent expected report and digest required"
        else:
            add("registry", [registry(ctx, options["registry"])], ["registry"])

    def flow():
        a = adapter(src, "workflow")
        ids = by_row["workflow"]
        add("workflow", [a.bind(root, src, reserved[ids[0]], False)], ids)

    collect("overlap", lambda: add("overlap", adapter(src, "overlap").jobs(root, src),
                                   [*by_row["overlap"], "a5-check"]))

    def shadow():
        a = adapter(src, "shadow")
        ids = [k for k, s in slots.items() if s["row"] == "shadow"]
        commands = a.jobs(root, src, slots)
        if actual is not None:
            a.routes(commands, actual)
        add("shadow", commands, ids)
        chain = ["a5-check", *(j["keys"][0] for j in commands)]
        out["requires"].extend([x, y] for x, y in zip(chain, chain[1:]))

    collect("shadow", shadow)
    collect("specification", lambda: add("specification", adapter(src, "specification").jobs(root, src),
                                         by_row["specification"]))

    def modes():
        a = adapter(src, "modes")
        jobs = a.jobs(root, src)
        if actual is not None:
            a.routes(jobs, actual)
        add("modes", list(jobs.values()), [k for m in a.PROFILES for k in a.keys(m)])

    collect("modes", modes)

    def modegate():
        a = adapter(src, "modegate")
        add("modegate", a.jobs(root, src, reserved), a.KEYS)
        out["requires"].append(["legacy/current-build", "generator-controls"])

    def assisted():
        a = adapter(src, "assist")
        jobs = a.jobs(root, src, reserved, slots)
        seq = a.ids(slots)
        add("assist", jobs[:4], seq[:4])
        add("confirm", jobs[4:], seq[4:])
        out["requires"].extend(a.chain(slots))

    def modeclose():
        a = adapter(src, "modeclose")
        add("modeclose", a.jobs(root, src, reserved), a.KEYS)

    for label, fn in [("diagnose", diagnose), ("candidate", proposals), ("linked-infer", linked_inference),
                      ("certificate", certificate),
                      ("saturate", trace_saturate), ("prefix", trace_prefix), ("protected", trace_protected),
                      ("map", map_headers), ("counters", trace_counters),
                      ("editor", editor),
                      ("physical", physical), ("plan", reconstruct),
                      ("binding", binding), ("lowering", lowering),
                      ("specialize", specialize),
                      ("normalize", normalize), ("join", proof_join),
                      ("panel", panel), ("stress", stress), ("invoke", invoke),
                      ("invalidation", invalidation),
                      ("applications", applications), ("traversal", traversal),
                      ("pure", pure),
                      ("cleanup", cleanup),
                      ("recovery", recovery), ("loop-cleanup", loop_cleanup),
                      ("active", active), ("recurrence", recurrence),
                      ("lemma", lemma), ("transport", transport), ("comparisons", pairs),
                      ("match", matching),
                      ("extract", extract), ("structural", structural),
                      ("wand", wand), ("prune", prune),
                      ("views", views), ("matcher-adapter", matcher_adapter),
                      ("operators", operators), ("mixed", mixed),
                      ("adapter", adapting),
                      ("refine", refinement), ("potential", potential),
                      ("composition-law", lifetime),
                      ("controls", controls),
                      ("algorithm", algorithm), ("record-loop", record_loop),
                      ("record-map", record_map), ("record-reuse", record_reuse),
                      ("record-change", record_change),
                      ("tutorial-preparation", tutorial_preparation),
                      ("edits", edits), ("seals", seals), ("score", score), ("legacy-launch", legacy_launch),
                      ("selection", drawing),
                      ("first-pass", first_passes),
                      ("installations", installations),
                      ("driver-tests", driver_tests),
                      ("maintenance", maintenance),
                      ("decision", decisions),
                      ("complete", delivery),
                      ("checkpoint", checkpoints),
                      ("legacy-public", legacy_public),
                      ("legacy-history", legacy_history),
                      ("legacy-history-inner", legacy_history_inner),
                      ("legacy-v3-view", archived_snapshot),
                      ("modegate", modegate),
                      ("modeclose", modeclose),
                      ("assist", assisted),
                      ("legacy-generated", morelegacy),
                      ("legacy-priced", legacyprice),
                      ("legacy-extensions", extensions),
                      ("legacy-tables", tables),
                      ("registry", reg), ("workflow", flow), ("public", public)]:
        collect(label, fn)
    return out


def row_of(k, slots):
    """Preserve the original row for paired promotions and reproduction keys."""
    if k.startswith("confirm/slot/"):
        return "confirm/" + slots[k.removeprefix("confirm/")]["row"]
    if k in slots:
        return slots[k]["row"]
    if k.startswith("mode/"):
        return k.rsplit("/", 1)[0]
    return k.partition("/")[0]


def identity(job):
    return key([job["revision"], job["argv"], job["env"]])


def validate_entry(ctx, e):
    job = e["job"]
    fields(job, FIELDS + " output argv env")
    need(e["handler"] in HANDLERS, "unknown handler")
    need(job["keys"] and len(job["keys"]) == len(set(job["keys"])), "duplicate key within recipe")
    first = job["keys"][0]
    same({k: job[k] for k in FIELDS.split()}, ctx["reserved"][first], "reservation " + first)
    need(c.label(job["output"]) and type(job["argv"]) is list and job["argv"] and
         all(c.command_arg(s) for s in job["argv"]) and type(job["env"]) is dict and
         all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", k) and isinstance(v, str) and "\0" not in v
             for k, v in job["env"].items()), "invalid generated command")
    if ctx["reviewed"] is None:
        return
    routes = ctx["reviewed"]
    wave = routes[first]["wave"]
    for i, k in enumerate(job["keys"]):
        r = routes[k]
        allowed = e["handler"] in ("traversal", "source-package", "plain-lake", "specification", "edit", "stress", "invalidation", "applications")
        need(r["kind"] == "driver" or (allowed and r["kind"] == "additional"), "route kind " + k)
        same([r["ordinal"], r["wave"], r["output"], r["command"]], [i, wave, job["output"], key(job)],
             "reviewed command " + k)


def reconcile(ctx, book):
    """Retain conflicts and missing keys. A submitted command is never a default."""
    rows, errors = [], list(book["errors"])
    rejected, seen = set(), {}
    supplied = {j["keys"][0]: j for j in ctx["supplied"]}
    reviewing = ctx["reviewed"] is not None
    collisions = {}
    for i, entry in enumerate(book["entries"]):
        job = entry["job"]
        tag = entry["handler"]
        try:
            validate_entry(ctx, entry)
            if reviewing:
                same(job, supplied[job["keys"][0]], "submitted descriptor")
            aliases = [("ownership", k) for k in job["keys"]]
            aliases += [("output", job["output"]), ("command", identity(job))]
            for name, value in aliases:
                old = seen.setdefault((name, value), i)
                if old != i:
                    rejected.update([old, i])
                    collisions.setdefault((name, value), [old]).append(i)
        except (KeyError, IndexError, TypeError, ValueError) as exc:
            rejected.add(i)
            errors.append(dict(family=tag, reason=str(exc)))
    for (what, value), owners in collisions.items():
        errors.append(dict(family="collision", reason=what, value=value,
                           keys=[book["entries"][i]["job"]["keys"] for i in owners]))
    for i, entry in enumerate(book["entries"]):
        if i in rejected:
            continue
        tag, job = entry["handler"], entry["job"]
        first = job["keys"][0]
        route = ctx["reviewed"][first] if reviewing else None
        controller, reader = HANDLERS[tag]
        rows.append(dict(owner=first, handler=tag, index=entry["index"], keys=job["keys"],
                         controller=controller, reader=reader, job=job, digest=key(job),
                         wave=route["wave"] if route else None))
    if reviewing:
        positions = {k: i for i, k in enumerate(ctx["reviewed"])}
        rows.sort(key=lambda e: positions[e["owner"]])
    all_keys = [k for j in ctx["reserved"].values() for k in j["keys"]]
    bound = {k for e in rows for k in e["keys"]}
    need(len(all_keys) == len(set(all_keys)) and bound <= set(all_keys), "bad reservation table")
    if reviewing:
        same(sorted(all_keys), sorted(ctx["reviewed"]), "reviewed identities")
    unresolved = [k for k in all_keys if k not in bound]
    counts = Counter(row_of(k, ctx["slots"]) for k in unresolved)
    paired = Counter(ctx["slots"][k]["row"] for k in unresolved if k in ctx["slots"]
                     and ctx["slots"][k]["protocol"] == "paired")
    missing = [{"row": r, "keys": n} for r, n in sorted(counts.items(), key=lambda t: (-t[1], t[0]))]
    # Selected unresolved prerequisites of otherwise identified handlers. Full
    # scheduling authority remains with coverage.check and b1_order.validate.
    series = ctx["by_row"]
    gate = next((k for k, s in ctx["slots"].items() if s["row"] == "acceptance"), None)
    edges = [*book["requires"], *ctx["lock"].get("requires", [])]
    if gate:
        edges.extend([gate, k] for k in ["legacy/current-build", "registry", *series["packages"], *series["workflow"]])
    edges.append(["legacy/current-build", "registry"])
    edges.extend(["registry", k] for k in series["packages"])
    edges.extend([k, series["workflow"][0]] for k in ["registry", *series["packages"]])
    edges.extend([k, series["automatic"][0]] for k in
                 ("engine-freeze", "contract-seal", "client-seal", "transfer-publication"))
    edges.append([series["automatic"][0], "public-score"])
    edges.append(["public-score", "selection"])
    first = [k for k,s in ctx["slots"].items() if s["row"] in ("providers", "combined-transfer", "loop-transfer")]
    edges.extend(["selection", k] for k in first)
    edges.extend([k, "first-seal"] for k in first)
    gaps = defaultdict(set)
    for left, right in edges:
        if left not in bound and right in bound:
            gaps[left].add(right)
    if "driver-tests" in unresolved:
        gaps["driver-tests"].add("*")
    return dict(schema=SCHEMA, status="reviewed-static" if reviewing else "proposal-only",
                source=ctx["src"]["commit"], review=ctx["pin"] if reviewing else None,
                scope=None if reviewing else ctx["pin"], reservations=len(all_keys), boundKeys=len(bound),
                jobs=rows, missingInputs=book["missing"], conflicts=errors, unresolved=unresolved,
                unresolvedByRow=missing, pairedUnresolvedByRow=dict(paired), gates=book["gates"], requires=book["requires"],
                openPrerequisites={k: sorted(v) for k, v in gaps.items()},
                execution=False, acceptance=False)


def semantic(ctx, joins, roles, option_pin):
    """Compute the same post-review policy as the independent event reader."""
    need(ctx["reviewed"] is not None, "approved edit sequence required")
    src = ctx["src"]
    adapter(src, "edit_join")
    reader = adapter(src, "edit_review")
    return reader.comparisons(ctx["root"], joins, src, roles, review=ctx["pin"], options=option_pin,
                              snapshot=ctx["lock"]["snapshot"],
                              checkpoint=ctx["reviewed"]["checkpoint-11"]["wave"])


def resolve(release, snapshot, policy, pin, root, options, plan=None):
    """Read reviewed files or a planning scope. No observations are accepted here."""
    ctx = context(release, snapshot, policy, pin, root, plan)
    book = candidates(ctx, options)
    table = reconcile(ctx, book)
    table["options"] = key(options)
    table["semantic"] = dict(status="requires-reviewed-roles", count=20)
    if plan is not None:
        path = options.get("joins")
        if table["conflicts"]:
            table["semantic"]["status"] = "conflict"
        elif path is None:
            table["missingInputs"]["joins"] = "separate sibling for the 20 semantic comparisons"
            table["semantic"]["status"] = "missing-joins"
        else:
            policy = semantic(ctx, Path(path), book["roles"], table["options"])
            table["semantic"] = dict(status="separate-approval-required", count=20,
                                     policy=policy, proposedPin=key(policy))
    return table


def dispatch(release, snapshot, plan, review, pin, root, options, owner):
    """Read-only selection by first key. Never accept a cached table or an argv.

    The supervisor must authenticate prerequisites and all profile-specific pins.
    This function resolves command identity and never grants launch permission.
    """
    need(plan is not None, "reviewed plan required")
    table = resolve(release, snapshot, review, pin, root, options, plan)
    need(table["status"] == "reviewed-static" and not table["conflicts"], "conflicting commands")
    rows = [r for r in table["jobs"] if r["owner"] == owner]
    need(len(rows) == 1, "unresolved reservation or non-owner key")
    return dict(binding=rows[0], review=pin, options=table["options"], execution=False, acceptance=False,
                unresolvedKeys=len(table["unresolved"]), openPrerequisites=table["openPrerequisites"])


def dispatch_join(release, snapshot, plan, review, pin, root, options, index, authorization):
    """Validate an independent policy pin. Produces no execution or semantic verdict."""
    need(plan is not None and type(index) is int and 0 <= index < 20, "semantic group index")
    table = resolve(release, snapshot, review, pin, root, options, plan)
    links = table["semantic"]
    need(not table["conflicts"] and links["status"] == "separate-approval-required", "no join policy")
    policy = links["policy"]
    same(key(policy), authorization, "separate semantic authorization")
    return dict(binding=policy["groups"][index], review=pin, authorization=authorization,
                afterWave=policy["afterWave"], beforeWave=policy["beforeWave"],
                controller="b1_edit_join.process", reader="b1_edit_join.verify", execution=False, acceptance=False)


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for k in ("release", "snapshot", "policy", "root", "options"):
        p.add_argument(k, type=Path)
    for k in ("pin", "options-pin"):
        p.add_argument("--" + k, required=True)
    p.add_argument("--plan", type=Path)
    kind = p.add_mutually_exclusive_group()
    kind.add_argument("--owner")
    kind.add_argument("--join-index", type=int)
    p.add_argument("--join-pin")
    a = p.parse_args()
    options = c.read(a.options, a.options_pin)
    need((a.join_index is None) == (a.join_pin is None), "use --join-index and --join-pin together")
    if a.join_index is not None:
        result = dispatch_join(a.release, a.snapshot, a.plan, a.policy, a.pin, a.root, options,
                               a.join_index, a.join_pin)
    elif a.owner is not None:
        result = dispatch(a.release, a.snapshot, a.plan, a.policy, a.pin, a.root, options, a.owner)
    else:
        result = resolve(a.release, a.snapshot, a.policy, a.pin, a.root, options, a.plan)
    sys.stdout.buffer.write(c.encode(result) + b"\n")
    if result.get("conflicts"):
        raise SystemExit(2)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, IndexError, TypeError, ValueError) as exc:
        raise SystemExit("resolver rejected: " + str(exc))
