"""Single-slot, numeric-cut comparisons. The supervisor supplies execution.

Each owner has its own physical proof, numeric dispatch and separate audit.
This narrower comparison does not cover every infer arm or claim acceptance.
"""
from pathlib import Path
import json
import os
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE + "b1_infer.py"
sys.path.insert(0, str(ROOT / BASE))
import b1_coverage as cov
from b1_coverage import key, need, fields
from development import phases
from predecessor import digest, same
import framework_measure as meter

catalog = phases.c
replay = phases.driver.replay
SCHEMA = "theseus.b1-numeric/1"
MEASURED, AUDIT = "NumericInput", "NumericCheck"
NS = "Theseus.Tests.NumericInput"
CAP = dict(seconds=240, rss_mib=6144, fresh=True)
# Case -> public template method, positive pace, per-back-edge slots, local proof edges.
CASES = {
    "stride": ("rule", 3, 0, "loop"),
    "series": ("invocation", 2, 0, "call traverse advance"),
    "erase": ("clear", 1, 0, "advance"),
    "scan": ("scan", 1, 4, "ready advance terminal"),
    "reverse": ("operation", 1, 1, "stable executeTurn advance"),
    "checksum": ("invocation", 1, 1, "call traverse retirement advance"),
}
METHOD = dict(zip("deletion branch-interval-affine widening conjunction constrained".split(),
                  "deletion branch widening conjunction constrained".split(), strict=True))
NUMERIC = {
    "explicit": (None, "explicitPart capStart capNext fieldsStart fieldsNext manualDrop", 0),
    "templates": (None, "", 0),
    "mathematical": ("infer_all", "inferCap inferFields inferDrop caps rates fees choose", 0),
    "no-rank": ("omit_rank", "inferCap inferFields manualDrop caps rates fees", 1),
    "no-invariant": ("omit_invariant", "explicitPart capStart capNext inferFields inferDrop rates fees choose", 2),
    "no-fields": ("omit_fields", "inferCap explicitPart fieldsStart fieldsNext inferDrop caps choose", 2),
}
UNBOUND = {"physical": "missing matched physical inference and link",
           "with-lemma": "missing independent helper-assisted operation and link"}
SCOPES = {"infer": "invariant rank traversal operation link", "candidate": "invariant rank operation"}
CONTROL = {
    "stride": ("changed-stride", "changedStride"),
    "erase": ("bad-alias", "overlap"),
    "scan": ("terminal-cost", "terminal"),
    "reverse": ("stale-generation", "staleGeneration"),
    "checksum": ("overlarge-sum", "overflow"),
}
BAD = "proof:false-initiation proof:false-step proof:false-final report:timeout-as-refutation".split()


def rows(matrix):
    """Only original fixed first-pass compare owners. Never interpret promotion as repetition."""
    selected = [r for r in matrix["rows"] if r["id"] in SCOPES]
    same([r["id"] for r in selected], list(SCOPES), "numeric row order")
    for r in selected:
        same(r["applications"], list(CASES), "numeric site order")
        arms = list(METHOD) if r["id"] == "candidate" else [
            "explicit", "templates", "physical", "mathematical", "with-lemma",
            "no-rank", "no-invariant", "no-fields"]
        same(r["arms"], arms, "numeric arm order")
    result = {}
    for slot in cov.slots(dict(matrix, rows=selected), []):
        site, row = slot["case"], slot["row"]
        same([slot[k] for k in "trial protocol output lane input cohort condition".split()],
             [1, "compare", "first", "serial", "domain-assisted", "public", None], "slot scope")
        controls = ["proof:unproved-ghost", "proof:nondecreasing-rank"]
        if site in CONTROL:
            controls.append("proof:" + CONTROL[site][0])
        same(slot["controls"], controls if row == "infer" else BAD, "slot controls")
        same(slot["replay"], SCOPES[row].split(), "replay roles")
        result["slot/" + slot["slot"]] = slot
    need(len(result) == 78, "incomplete numeric matrix")
    return result


def selected(slot):
    k = "slot/" + slot["slot"]
    same(slot, rows(cov.policies()[1])[k], "pinned numeric slot")
    need(slot["arm"] not in UNBOUND, "unimplemented comparison")
    return k


def application(slot):
    """Emit one new derivation. No expected answer, controls or other endpoint imported by name."""
    site, arm = slot["case"], slot["arm"]
    mod = site.capitalize()
    common = f"Templates.{mod}.{CASES[site][0]}"
    imports = ["Template" + mod]
    source = ""
    if arm in METHOD:
        method = METHOD[arm]
        source = f"""theorem found : infer (profile .{site}) .{method} = .ok (proposal .{site} .{method}) := rfl

theorem validated : Verified (profile .{site}) (proposal .{site} .{method}) := accepted found

theorem preservedBox {{v : Point}} (h : holds (proposal .{site} .{method}).facts v)
    (go : allowed (profile .{site}) v .back) :
    (proposal .{site} .{method}).upper.covers (profile .{site}) (move (profile .{site}) v) ∧
    holds (proposal .{site} .{method}).facts (move (profile .{site}) v) :=
  Framework.Propagation.fixed validated h go

theorem descending {{v : Point}} (h : holds (proposal .{site} .{method}).facts v)
    (go : allowed (profile .{site}) v .back) : rank (move (profile .{site}) v) < rank v :=
  (validated.step h go).2

def inferredFacts : Templates.Facts .{site} where
  valid := holds (proposal .{site} .{method}).facts
  init := validated.init
  read := validated.read
  step := fun h go => ⟨(preservedBox h go).2, descending h go⟩

"""
        proof = f"{common} inferredFacts"
    elif arm == "templates":
        proof = f"{common} (Templates.direct .{site})"
    else:
        imports.append("RemoveMode")
        source = "open Remove\n"
        if arm == "explicit":
            proof = f"""{common} (assemble .{site}
    (explicitPart (capStart .{site}) (capNext .{site}))
    (explicitPart (fieldsStart .{site}) (fieldsNext .{site})) (manualDrop .{site}))"""
        else:
            proof = f"by {NUMERIC[arm][0]} .{site} using {common}"
    return "\n".join("import " + name for name in imports) + f"""

namespace {NS}
open Framework.Propagation PropagationCases
set_option maxHeartbeats 2000000
{source}theorem application : Templates.{mod}.Goal := {proof}
#print axioms application
end {NS}
"""


def facts(site, arm):
    """Independent numeric oracle, applied exclusively in the downstream audit."""
    _, d, fee, _ = CASES[site]
    before = [] if arm == "constrained" or d > 1 else [".exactEnd"]
    caps = [d-1] if arm == "constrained" else range(d-1, 5)
    return [*before, *(f".cap {x}" for x in caps), f".stride {d}", f".slots {fee}"]


def names(values):
    return "[" + ", ".join("``" + n for n in values) + "]"


def audit(slot):
    """Require the real proof dependencies. Keep the negative controls off the measured path."""
    site, arm = slot["case"], slot["arm"]
    common, pace, fee, local = CASES[site]
    target = "Templates." + site.capitalize() + "."
    required = [target + common, "Templates.Facts.init", "Templates.Facts.step",
                *(target + x for x in local.split())]
    blocked = [target + "template", target + "automatic", "Templates.inferred", "Templates.same",
               "PropagationCases.checked", "PropagationCases.success"]
    # Same proof-endpoint exclusion as TemplateAudit. Single-quoted names
    # allow a blocked reference even if this site's imports never define it.
    earlier = [
        "WhileSearch.scan", "Erase.clearAll", "Theseus.Library.IntList.reverse_loop",
        "Theseus.Applications.Nodes.stableTurn", "Theseus.Applications.Nodes.reversePath",
        *("Theseus.Tests." + n for n in (
            "PropagationControls InvariantSeries InvariantList RecurrenceSeries.traverse "
            "RecurrenceSeries.call RecurrenceSeries.invocation RecurrenceChecksum.traverse "
            "RecurrenceChecksum.call RecurrenceChecksum.invocation RecurrenceChecksum.run "
            "AuxiliaryReverse.operation PropagationStride.traverse PropagationStride.rule "
            "PropagationScan PropagationErase PropagationSeries PropagationChecksum PropagationReverse"
        ).split()),
    ]
    roots = ["PropagationCases.source"]
    if arm in METHOD:
        blocked.append("Templates.direct")
        required += ["NumericInput.inferredFacts", "NumericInput.validated", "NumericInput.found",
                     "NumericInput.preservedBox", "NumericInput.descending", "Framework.Propagation.fixed",
                     "infer", "proposal", "accepted", "Verified.read", "Verified.init", "Verified.step"]
        check = f"""
theorem candidate : (proposal .{site} .{METHOD[arm]}).facts = [{','.join(facts(site, arm))}] := rfl

theorem wrongInitial : trial (profile .{site}) .positive .initiation = false := rfl

theorem wrongStep : trial (profile .{site}) (.stride 0) .step = false := rfl

theorem wrongFinal :
    let p := profile .{site}
    let endPoint := move p (start 1)
    holds (proposal .{site} .{METHOD[arm]}).facts endPoint ∧
    allowed p (start 1) .back ∧ allowed p endPoint .exhausted ∧ ¬endPoint.x = 0 := by
  refine ⟨(NumericInput.validated.step (NumericInput.validated.init 1) Nat.zero_lt_one).1, ?_⟩
  change 0 < (1 : Nat) ∧ (1 : Nat) ≤ {pace} ∧ ¬({pace} : Nat) = 0
  decide

theorem unknown :
    infer (profile .{site}) .widening 7 = .error (.unknownFuel (.finite {11*pace})) := rfl
"""
        roots += ["candidate", "wrongInitial", "wrongStep", "wrongFinal", "unknown",
                  "PropagationCases.terminalMismatch", "PropagationControls.widened"]
    else:
        blocked += ["infer", "proposal", "accepted"]
        if arm == "templates":
            required += ["Templates.direct", "Basis.start", "Basis.move"]
        else:
            blocked.append("Templates.direct")
            options = {w for _, ns, _ in NUMERIC.values() for w in ns.split()}
            active = NUMERIC[arm][1].split()
            required += ["Remove.assemble", *("Remove." + x for x in active)]
            blocked += ["Remove." + x for x in sorted(options.difference(active))]
        check = f"""
theorem noGhost (f : Templates.Facts .{site}) : ¬f.valid ⟨1,0,1,0⟩ := by
  intro h
  have bad : (0 : Nat) = {pace}*1 := (f.read h).stride
  contradiction
"""
        roots += ["noGhost", "PropagationControls.stalled"]
        if site in CONTROL:
            roots.append("PropagationControls." + CONTROL[site][1])
    return f"""import NumericInput
import PropagationControls
import tests.framework.AuditModules

namespace Theseus.Tests.NumericCheck
open Lean Framework.Propagation PropagationCases

theorem shape : profile .{site} = ⟨{pace},{fee},{str(site == "scan").lower()}⟩ := rfl
{check}
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let some (.thmInfo op) := env.checked.get.find? ``NumericInput.application | throwError "missing operation"
  let some (.thmInfo ref) := env.checked.get.find? ``{target}template | throwError "missing public type"
  unless Kernel.isDefEqGuarded env {{}} op.type ref.type && op.value.eta.isAppOf ``{target}{common} do
    throwError "wrong operation or dispatch"
  let blocked := {names(blocked)} ++ [{",".join(chr(96) + n for n in earlier)}]
  checkPass env [``NumericInput.application] blocked {names(required)}
  checkModules env [`NumericInput] blocked [``NumericInput.application]
  checkPass env {names(["shape", *roots])} [] []

end Theseus.Tests.NumericCheck
"""


def design(folder, slot):
    """Extract only the support reachable from the two generated modules."""
    data = {MEASURED: application(slot), AUDIT: audit(slot)}
    graph, native = {}, {}
    for name in ("templates", "remove-inference"):
        with phases.register(name) as case:
            for both, member in [(graph, "graph"), (native, "native")]:
                for m, item in case[member].items():
                    same(both.setdefault(m, item), item, "ambiguous support " + m)
    for m, text in data.items():
        need(m not in graph, "new module collides")
        deps = re.findall(r"^import (\S+)$", text, re.M)
        graph[m] = dict(base=str(folder), path=str(folder / (m+".lean")), imports=deps, compile=True)
    order, seen, live = [], set(), set()

    def visit(m):
        if m in seen or m.partition(".")[0] in catalog.EXTERNAL:
            return
        need(m in graph and m not in live, "missing or circular support " + m)
        live.add(m)
        for dep in graph[m]["imports"]:
            visit(dep)
        live.remove(m)
        seen.add(m)
        if graph[m]["compile"]:
            order.append(m)
    visit(AUDIT)
    need(not {"RemoveSites", "TemplateAudit", "RemoveAudit"}.intersection(seen)
         and order.index(MEASURED) < order.index("PropagationControls") and order[-1] == AUDIT,
         "other comparison or control before measurement")
    same(sorted(native), ["Program", "RecurrenceSource", "StrideSource"], "native panel")
    need(set(native) <= seen, "missing native input")
    return data, dict(root=AUDIT, graph={k: graph[k] for k in sorted(seen)}, native=native, order=order)


def inputs(case):
    files = set(catalog.TOOLS) | {SELF, BASE+"b1_order.py", BASE+"b1_coverage.py", BASE+"pair/generate.py",
                                 BASE+"matrix/check.py", BASE+"matrix/plan.json", "scripts/framework_measure.py",
                                 "examples/library/search.hpp", "examples/library/search_selection.cpp",
                                 "examples/library/int_list.hpp"}
    files.update(d["path"] for m,d in case["graph"].items() if m not in {MEASURED, AUDIT, *case["native"]})
    files.update(f for unit in case["native"].values() for f in unit["files"])
    return sorted(files)


def candidate_sources(slots):
    """The five proposals differ in terms, never in module imports."""
    files = set()
    for site in CASES:
        group = [s for s in slots if s["case"] == site]
        same([s["arm"] for s in group], list(METHOD), "method order")
        _, graph = design(ROOT, group[0])
        for slot in group[1:]:
            same(re.findall(r"^import (\S+)$", application(slot), re.M),
                 graph["graph"][MEASURED]["imports"], "method imports")
            same(re.findall(r"^import (\S+)$", audit(slot), re.M),
                 graph["graph"][AUDIT]["imports"], "audit imports")
        files.update(inputs(graph))
    return sorted(files)


def environment():
    """Match the pinned development roots without shelling out to Lake in the reader."""
    tool = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    prefix = (Path(os.environ.get("ELAN_HOME", Path.home()/".elan"))/"toolchains"/tool).resolve()
    roots = [ROOT/".lake/packages"/m/".lake/build/lib/lean" for m in ("Qq", "batteries", "iris/Iris")]
    paths = dict(lean=prefix/"bin/lean", checker=prefix/"bin/leanchecker", lake=prefix/"bin/lake",
                 clang=Path("/usr/bin/clang++-22"), importer=ROOT/catalog.BINARY)
    return dict(roots=[str(f.resolve()) for f in [*roots, prefix/"lib/lean"]],
                tools={k: dict(path=str(p)) for k,p in paths.items()})


def command(root, src, slot, system):
    out = "numeric-" + slot["slot"]
    folder = root/out/"trial"
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    work = folder / "objects"
    # The anchor is exactly the dedicated measured command, not the final audit.
    argv = [system["tools"]["lean"]["path"], "-j1", "-R", str(root/out), "-o",
            str(work/(MEASURED+".olean")), str(root/out/(MEASURED+".lean"))]
    return dict(keys=["slot/"+slot["slot"]], output=out, revision=src["commit"],
                policy=key([spec]), lane="serial", condition=None, argv=argv, env=replay.env(work, system))


def location(root, src):
    need(Path.cwd() == catalog.ROOT == ROOT and Path(__file__).absolute() == ROOT / SELF and
         Path(meter.__file__).resolve() == ROOT / "scripts/framework_measure.py", "uninstalled numeric reader")
    need(sys.flags.isolated and sys.dont_write_bytecode and root.is_absolute() and root == root.resolve()
         and not root.is_relative_to(ROOT) and not set(":\n\r\\").intersection(str(root)), "caller root")
    same(src["files"][SELF]["sha256"], digest(ROOT / SELF), "reader revision")


def bind(root, src, slot):
    location(root, src)
    selected(slot)
    return command(root, src, slot, environment())


def project(root, src, slots, routes=None, *, include_numeric=False):
    """Filter the real coverage inventory while preserving all unresolved keys."""
    location(root, src)
    base = rows(cov.policies()[1])
    current = {k:s for k,s in slots.items() if s["row"] in SCOPES}
    same([k for k,s in current.items() if s["protocol"] == "compare"], list(base), "base series")
    system = environment()
    jobs, missing, last = {}, {}, {}
    for k,s in current.items():
        row = s["row"]
        if s["protocol"] != "compare":
            missing[k] = "paired decision requires its own protocol"
            continue
        same(s, base[k], "reviewed comparison")
        if s["arm"] in UNBOUND:
            missing[k] = UNBOUND[s["arm"]]
            continue
        if row == "infer" and not include_numeric:
            missing[k] = "partial numeric implementation only, no independent link"
            continue
        job = command(root, src, s, system)
        if routes is not None:
            route = routes[k]
            same([route[f] for f in ("command","output","ordinal")], [key(job), job["output"], 0], "command")
            need(last.get(row, 0) < route["wave"], "comparison wave order")
            last[row] = route["wave"]
        jobs[k] = job
    return jobs, missing


def approved(release, snapshot, plan, review, pin, root, *, include_numeric=False):
    routes = dict(cov.check(release, snapshot, plan, review, pin)["final"])
    lock = cov.read(review, pin)
    src = cov.read(snapshot, lock["snapshot"])["source"]
    _, matrix, panel = cov.policies()
    slots, _ = cov.inventory(matrix, panel, lock["decisions"])
    return src, *project(root, src, slots, routes, include_numeric=include_numeric)


def setup(root, src, slot, job):
    """Seal the exact import graph, native recipes, source bodies, toolchain and support."""
    same(job, bind(root, src, slot), "approved numeric job")
    folder = root/job["output"]
    texts, case = design(folder, slot)
    files = {}
    for f in inputs(case):
        p = ROOT/f
        need(p.resolve() == p and p.is_relative_to(ROOT), "indirect source " + f)
        files[f] = digest(p)
        same(files[f], src["files"][f]["sha256"], "snapshot source " + f)
    for name, rels in [("Search", ("search.hpp","search_selection.cpp")), ("IntList", ("int_list.hpp",))]:
        code = (ROOT / f"Theseus/Library/{name}/Library.lean").read_text().splitlines()
        for rel in rels:
            f = "examples/library/" + rel
            need(code.count(f"-- {f} SHA256 {files[f]}") == 1, "stale linked source " + f)
    system = environment()
    for tool in system["tools"].values():
        tool["sha256"] = digest(Path(tool["path"]).resolve(strict=True))
    for path in system["roots"]:
        base = Path(path)
        need(base.is_dir() and not any(os.path.lexists(base/catalog.obj(n)) for n in case["graph"]),
             "external module shadowing")
    pins = replay.support_pins(dict(cases={"numeric":case}))
    generated = {m: cov.digest(text.encode()) for m,text in texts.items()}
    context = dict(case=case, files=files, generated=generated, limits=CAP, system=system, pins=pins)
    return folder, texts, context


def steps(folder, ctx):
    trial = folder/"trial"
    system, case = ctx["system"], ctx["case"]
    env = replay.env(trial/"objects", system)
    for name, argv, output in replay.commands(trial, case, system, True):
        yield dict(name=name, argv=argv, env=env, cwd=str(ROOT), output=output)
    # The ordinary fresh pass replays the audit. Also request the new positive root explicitly.
    yield dict(name="fresh-input", argv=[system["tools"]["checker"]["path"], "--fresh", "-v", MEASURED],
               env=env, cwd=str(ROOT), output=None)


def marker(slot, lines):
    """The tactic itself has already checked the exact Lean types and assumption failures."""
    name = NS + ".application"
    expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    tactic, _, count = NUMERIC.get(slot["arm"], (None, None, 0))
    same(len(lines), 2 if tactic else 1, "measured report count")
    same(lines[-1], expected, "operation assumptions")
    if not tactic:
        return []
    info = json.loads(lines[0])
    fields(info, "root residuals")
    same(lines[0], json.dumps(info, ensure_ascii=False, separators=(",", ":")), "compact diagnostic")
    same(info["root"], name, "residual owner")
    goals = info["residuals"]
    need(type(goals) is list and len(goals) == count and all(type(t) is str and t for t in goals),
         "residual count")
    profile = "(profile Loop." + slot["case"] + ")"
    def omitted(field):
        return [f"Initial ({field} {profile})", f"Preserve {profile} ({field} {profile})"]
    expected = {"omit_rank": ["Descent " + profile], "omit_invariant": omitted("Cap"),
                "omit_fields": omitted("Fields"), "infer_all": []}
    same(goals, expected[tactic], "omitted obligations")
    return goals


def stage_file(folder, tag, suffix):
    dest = folder if tag == "fresh-input" else folder/"trial"
    return dest/(tag + "." + suffix)


def intval(n, minimum=0):
    need(type(n) is int and n >= minimum, "invalid charge")
    return n


def stage_row(step, log, events, previous, end, after):
    """Replay-compatible child stamp. Correlate charged intervals to the outer clock."""
    fields(events, "startNs endNs exit userUs systemUs peakKiB")
    lo, hi = intval(events["startNs"], 1), intval(events["endNs"], 1)
    need(previous <= lo < hi <= end and hi-lo <= CAP["seconds"]*10**9, "child clock or timeout")
    same(events["exit"], 0, "child exit")
    need(intval(events["peakKiB"], 1) <= CAP["rss_mib"]*1024, "child peak")
    intval(events["userUs"])
    intval(events["systemUs"])
    if step["output"] is None:
        need(after is None, "unrequested artifact")
    else:
        need(after is not None, "missing artifact")
    return dict(command=step["argv"], log=log.name, log_sha256=digest(log), status=0,
                wall_s=(hi-lo)/10**9, peak_kib=events["peakKiB"],
                before=after if step["name"].startswith("read-") else None, after=after)


def lex(source, suffix):
    return len(meter.WORD.findall(meter.strip_comments(source, suffix)))


def costs(ctx, folder, texts):
    """Whole files once per slot. No savings or allocation to individual lemmas."""
    files = {f:lex((ROOT/f).read_text(), Path(f).suffix)
             for f in ctx["files"] if Path(f).suffix in (".lean", ".cpp", ".hpp", ".py")}
    generated = {m:lex(text, ".lean") for m,text in texts.items()}
    native = {m:lex((folder/"trial/translations"/(m+".lean")).read_text(), ".lean")
              for m in ctx["case"]["native"]}
    return dict(wholeFiles=files, generated=generated, translated=native,
                generatedBytes={m:(folder/"trial/objects"/catalog.obj(m)).stat().st_size for m in texts})


def summarize(steps_and_events, start, end):
    buckets = {}
    elapsed = 0
    for name, event in steps_and_events:
        if name == "compile-" + MEASURED:
            bucket = "application"
        elif name == "compile-" + AUDIT:
            bucket = "audit"
        elif name in ("fresh-input", "fresh", "replay"):
            bucket = "replay"
        elif name in ("objects", "closure", "support"):
            bucket = "inspection"
        elif name.startswith(("write-", "read-")):
            bucket = "translation"
        else:
            bucket = "prerequisite"
        cur = buckets.setdefault(bucket, dict(commands=0, wallNs=0, userUs=0, systemUs=0, peakKiB=0))
        cur["commands"] += 1
        delta = event["endNs"] - event["startNs"]
        elapsed += delta
        cur["wallNs"] += delta
        for field in ("userUs", "systemUs"):
            cur[field] += event[field]
        cur["peakKiB"] = max(cur["peakKiB"], event["peakKiB"])
    need(end-start >= elapsed and buckets["application"]["commands"] == buckets["audit"]["commands"] == 1
         and buckets["replay"]["commands"] == 3, "incomplete accounting")
    return dict(stages=buckets, durationNs=end-start, otherNs=end-start-elapsed)


def record(folder, ctx, texts, slot, job, pin, start, end, events):
    """Reconstruct from live files. Never use a retained plan as the recipe."""
    need(type(pin) is str and re.fullmatch("[a-f0-9]{64}", pin), "review pin")
    need(intval(start, 1) < intval(end, 1) and type(events) is list, "job clock")
    for m,text in texts.items():
        need((folder/(m+".lean")).read_bytes() == text.encode(), "generated input drift")
    trial = folder/"trial"
    rows, prior = [], start
    for step, ev in zip(steps(folder, ctx), events, strict=True):
        tag, output = step["name"], step["output"]
        log = stage_file(folder, tag, "log")
        actual = digest(Path(output)) if output else None
        saved = stage_row(step, log, ev, prior, end, actual)
        same(replay.read(stage_file(folder,tag,"json")), saved, "child receipt " + tag)
        if tag == "compile-" + MEASURED:
            same([step["argv"],step["env"]], [job["argv"],job["env"]], "anchor")
            residuals = marker(slot, log.read_text().splitlines())
        if tag == "compile-" + AUDIT:
            need(log.read_bytes() == b"", "unexpected audit output")
        if tag == "fresh-input":
            same(log.read_text().splitlines(), ["replaying NumericInput with --fresh"], "fresh application")
        rows.append((tag,ev))
        prior = ev["endNs"]
    inspected = replay.verify(trial, ctx["case"], ctx)
    same(inspected["checked"], ctx["case"]["order"], "kernel scope")
    need(inspected["fresh"] is True and MEASURED in inspected["checked"], "lost input replay")
    # Seal the whole retained tree as well as command receipts, including generated source.
    manifest = {}
    for p in sorted(folder.rglob("*")):
        need(not p.is_symlink(), "indirect artifact")
        if p == folder/"receipt.json" or p.is_dir():
            continue
        need(p.is_file() and p.stat().st_nlink == 1, "aliased or special artifact")
        manifest[str(p.relative_to(folder))] = digest(p)
    endpoints = dict(operation=NS+".application", audit=AUDIT)
    if slot["row"] == "candidate":
        endpoints.update(invariant=NS+".preservedBox", rank=NS+".descending")
    else:
        site = slot["case"]
        nested = {"stride":"loop","series":"traverse","erase":"clear","scan":"scan",
                  "reverse":"stable","checksum":"traverse"}
        endpoints.update(invariant="Theseus.Tests.Templates.Facts.init", rank="Theseus.Tests.Templates.Facts.step",
                         traversal="Theseus.Tests.Templates." + site.capitalize() + "." + nested[site])
    return dict(schema=SCHEMA, scope="numeric-cut", review=pin, command=key(job), slot=slot,
                context=key(ctx), sealed=manifest, inspected=key(inspected), startNs=start, endNs=end, events=events,
                elapsed=summarize(rows,start,end), prices=costs(ctx,folder,texts), endpoints=endpoints,
                residuals=residuals, missingRoles=[r for r in slot["replay"] if r not in endpoints])


def produce(root, src, slot, job, pin, invoke, clock=time.monotonic_ns):
    """Call invoke(step, merged_binary_stream) once per stage. Retain every attempted folder."""
    start = clock()
    folder, texts, ctx = setup(root, src, slot, job)
    folder.mkdir(mode=0o700)
    trial = folder/"trial"
    trial.mkdir()
    (trial/"objects").mkdir()
    (trial/"translations").mkdir()
    events, pending = [], "preparation"
    try:
        for m,text in texts.items():
            with (folder/(m+".lean")).open("xb") as out:
                out.write(text.encode())
        replay.stage(trial/"objects", ctx["case"], ctx["pins"])
        replay.publish(trial/"environment.json", replay.env(trial/"objects",ctx["system"]))
        for step in steps(folder,ctx):
            tag, output = step["name"], step["output"]
            pending = tag
            log = stage_file(folder, tag, "log")
            before = None
            if output and tag.startswith("read-"):
                before = digest(Path(output))
            elif output:
                need(not os.path.lexists(output), "preexisting result " + tag)
            with log.open("xb") as out:
                left = clock()
                result = invoke(dict(step, limits=CAP.copy()), out)
                right = clock()
            events.append(dict(result, startNs=left, endNs=right))
            after = digest(Path(output)) if output else None
            if before:
                same(before, after, "native read-back")
            row = stage_row(step, log, events[-1], start if len(events)==1 else events[-2]["endNs"], right, after)
            replay.publish(stage_file(folder,tag,"json"), row)
            if tag == "support":
                replay.verify_support(log.read_text().splitlines(),ctx["case"],trial,ctx["pins"])
        pending = "inspection"
        end = clock()
        data = record(folder,ctx,texts,slot,job,pin,start,end,events)
        same(setup(root,src,slot,job)[2], ctx, "inputs changed during operation")
        replay.publish(folder/"receipt.json", data)
    except BaseException as error:
        replay.publish(folder/"failed.json", dict(pending=pending, error=type(error).__name__,
                                                  startNs=start, endNs=clock(), events=events))
        raise
    return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(folder/"receipt.json"))


def check(root, src, slot, job, pin, before):
    """The supervisor authenticates the stamp independently, including the job's interval."""
    folder, texts, ctx = setup(root, src, slot, job)
    fields(before, "command startNs endNs exit sha256")
    same([before["command"], before["exit"]], [key(job),0], "slot stamp")
    same(sorted(p.name for p in folder.iterdir()),
         sorted(["trial","receipt.json","fresh-input.json","fresh-input.log",*(m+".lean" for m in texts)]),
         "unexpected files")
    path = folder/"receipt.json"
    need(folder.resolve() == folder and path.stat().st_nlink == 1, "indirect or aliased job")
    data = cov.read(path,before["sha256"])
    summary = record(folder,ctx,texts,slot,job,pin,before["startNs"],before["endNs"],data["events"])
    same(data,summary,"numeric receipt")
    same(digest(path),before["sha256"],"unstable receipt")
    return dict(status="numeric-only", acceptance=False, newBodyCredits=0, observation=before["sha256"],
                **{f:summary[f] for f in ("slot","elapsed","prices","endpoints","residuals","missingRoles")})
