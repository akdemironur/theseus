"""Three lemma approaches, independently projected for three public consumers.

Offline supervisor entry points only. Never execute a plan or dispatch a promotion.
"""
from pathlib import Path
import os
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE + "b1_lemma.py"
sys.path.insert(0, str(ROOT/BASE))
import b1_infer as n
import b1_linked_infer as j
import b1_links as links
from b1_infer import (MEASURED, AUDIT, CAP, cov, need, same, fields, key, digest, stage_row,
                      stage_file, steps, replay, intval, catalog)

SCHEMA = "theseus.b1-lemma/1"
DIR = "tests/framework/synthesis/"
SITES = ["erase", "reverse", "checksum"]
# Names in the existing three-way comparisons. Preserve the author-selected
# names to compare with source statements independently of the generated job.
ARMS = {"public-lookup": ("library", "byLibrary", "Library"),
        "explicit": ("manual", "byHand", "Manual"),
        "generated": ("generated", "bySearch", "Search")}
CONTROLS = ["proof:spurious-lemma", "proof:illicit-induction", "audit:cyclic-hint"]
PINS = {
    "ChainCompareAudit": "17ee441accae17182ddafd497ed881bf2f45d2300b421a2ce1771f46d1c4746b",
    "ChainCompareCaller": "a16fdebdd0aa18b784447966be7b5d11017007639036634e17b329afb3584319",
    "ChainCompareControls": "49565b4b83d0fcb9e9f39f24c44f4d09f7730be61a586e02e0dced099f138ce1",
    "ChainCompareLaw": "db1440ac9938b229a4dd8a3ae043be3afdce2b4ce1487c0ce0fb1bdc8b11b13a",
    "ChainCompareLibrary": "b58a9f50d9f113fa6311017e3599ecdf3cb5f89c362e6b06d615ed6295fb21ca",
    "ChainCompareManual": "55b05768d2438ca1ce00e81f904daad57ef96268bf92291ffba795cd94b9b9b1",
    "ChainCompareRun": "62fd8ec8c56914a21fee88d59e84690e1f37d18b85262a0f5dc875299c28db18",
    "ChainCompareSearch": "a18291cd97a07a4d51e50cd955b0520a6d61d24c15d5c46d0e6486dc2279c210",
    "EraseHelperAudit": "cb48b767226704dbb84efc4e1872a7a228168bae2f8b7668365abc011e63f096",
    "EraseHelperControls": "a392fb0c3158302479d05a172bcbbb3a36861679727e7fc890124903362188f9",
    "EraseHelperLaw": "a1b27891d010a399775f8121de96fb821c969a0fe87d8dec871380c89e114aa8",
    "EraseHelperRun": "9fb64d4edcec1ed5997bf0cb7ab37befc53b114f3b11e31238ac1d2013d36652",
}


def base_slots(matrix):
    row, = [r for r in matrix["rows"] if r["id"] == "lemma"]
    same(key(row), "2b1c067d8fe5ddc377228cf765eb8ce2c8770c49daddffa70b5c62d4d9d874fe", "lemma policy")
    result = {}
    for slot in cov.slots(dict(matrix, rows=[row]), []):
        same([slot[k] for k in "trial protocol output lane input cohort condition".split()],
             [1, "compare", "first", "serial", "domain-assisted", "public", None], "lemma scope")
        extra = ["proof:shared-child"] if slot["case"] == "reverse" else []
        same(slot["controls"], CONTROLS + extra, "lemma controls")
        same(slot["replay"], ["lemma", "invariant", "operation"], "lemma roles")
        result["slot/"+slot["slot"]] = slot
    roster(list(result.values()))
    return result


def roster(slots):
    same([(s["case"], s["arm"]) for s in slots],
         [(s, a) for s in SITES for a in ARMS], "lemma order")


def read(module):
    data = (ROOT/(DIR+module+".lean")).read_bytes()
    same(cov.digest(data), PINS[module], "lemma source " + module)
    return data.decode()


def part(text, start, stop):
    need(text.count(start) == 1 and text.count(stop) == 1 and
         text.index(start) < text.index(stop), "ambiguous proof boundary")
    return text[text.index(start):text.index(stop)]


def replace(text, before, after):
    same(text.count(before), 1, "changed proof boundary " + before)
    return text.replace(before, after)


def names(slot):
    """Law, operation and downstream root. No main is claimed at the split invocation."""
    first, second, _ = ARMS[slot["arm"]]
    if slot["case"] == "erase":
        return first, second, first+"Main"
    if slot["case"] == "reverse":
        return second, first+"Op", first+"Reverse"
    return second, first+"Checksum", first+"Checksum"


def ns(slot):
    return "Theseus.Tests." + ("EraseHelper" if slot["case"] == "erase" else "ChainCompare") + "."


def endpoints(slot):
    law, op, _ = names(slot)
    inv = {"erase":"model", "reverse":"update", "checksum":"restore"}[slot["case"]]
    return dict(lemma=ns(slot)+law, invariant=ns(slot)+inv, operation=ns(slot)+op)


def common():
    # The joint EraseHelperRun page originally imports the law solutions.
    # Split before the manual solution. Leave only Law in the shared scope.
    law = part(read("EraseHelperLaw"), "namespace Theseus.Tests.EraseHelper", "theorem library")
    run = part(read("EraseHelperRun"), "namespace Theseus.Tests.EraseHelper", "/-- Explicit comparator.")
    return ("import Theseus.Framework.AuxiliaryMode\nimport Theseus.Framework.Invoke\nimport Program\n\n"
            + law + "end Theseus.Tests.EraseHelper\n\n"+run+"end Theseus.Tests.EraseHelper\n")


def statement(text, root):
    lines = [line for line in text.splitlines() if line.startswith("theorem "+root+" : ")]
    need(len(lines) == 1 and " := " in lines[0], "missing original application " + root)
    return lines[0]+"\n"


def application(slot):
    """Use precisely one method source, including any authored fallback."""
    site, arm = slot["case"], slot["arm"]
    law, op, root = names(slot)
    namespace = ns(slot)[:-1]
    if site == "erase":
        run = read("EraseHelperRun")
        laws = read("EraseHelperLaw")
        if arm == "explicit":
            body = part(run, "theorem fold ", "theorem byLibrary ")
        elif arm == "generated":
            body = part(laws, "theorem generated ", "#print axioms library")
        else:
            body = part(laws, "theorem library ", "theorem generated ")
            # Expose the failed fixed-grammar probe before the public List rewrite.
            body = replace(body, "  intro v xs\n", "  intro v xs\n  fail_if_success cpp_aux_lookup\n")
        header = "import LemmaCommon\n\nnamespace "+namespace+"\n"
        body += "open Logic _root_.Erase\n\n"
    else:
        method = "ChainCompare"+ARMS[arm][2]
        run = read("ChainCompareRun")
        whole = read(method)
        header = "import ChainCompareCaller\n\n"
        body = whole[whole.index("namespace "+namespace):whole.index("#print axioms ")]
    result = header + body + statement(run,op)
    if op != root:
        result += statement(run,root)
    return result + "\n#print axioms "+ns(slot)+root+"\nend "+namespace+"\n"


def controls(slot):
    """Keep the actual rejection attempts, then repair only via the selected law."""
    law, _, root = names(slot)
    nsname = ns(slot)[:-1]
    src = read("EraseHelperControls")
    source = part(src, "private theorem join ", "theorem witness ")
    cycle = replace(source, 'logInfo m!"detected {reason} after {used}"',
                    'logInfo "lemma controls checked rewrite cycle"')
    if slot["case"] == "erase":
        body = part(src, "namespace "+nsname, "private theorem join ")
        body = replace(body, "  rw [generated]\n", "  rw ["+law+"]\n")
        body = replace(body, "  cpp_aux_replay 1\n", "  rw ["+law+"]\n")
        body = replace(body, "  exact library v xs\n", "  exact "+law+" v xs\n")
        result = part(src, "theorem witness ", "#print axioms sameData")
        return ("import NumericInput\nimport ConditionsLoop\n\n"+body+cycle+
                replace(result, "VerifiedMain.only generatedMain", "VerifiedMain.only "+root)+
                "end "+nsname+"\n")
    body = part(read("ChainCompareControls"), "noncomputable section", "#print axioms base")
    body = replace(body, "\n  cpp_aux_replay 3\n", "\n  exact "+law+" γ xs b\n")
    return ("import NumericInput\n\n"+body+"end "+nsname+
            "\n\nnamespace Theseus.Tests.LemmaCycle\n"+cycle+"end Theseus.Tests.LemmaCycle\n")


def blocked(slot):
    others = [names(dict(slot, arm=arm))[0] for arm in ARMS if arm != slot["arm"]]
    return "["+", ".join("`"+ns(slot)+x for x in others)+"]"


def audit(slot):
    law, op, root = names(slot)
    site, arm = slot["case"], slot["arm"]
    namespace = ns(slot)[:-1]
    source = read(("EraseHelper" if site=="erase" else "ChainCompare")+"Audit")
    head = "import LemmaReject\nimport tests.framework.AuditModules\n\nnamespace "+namespace+"\n"
    check = "\nset_option maxHeartbeats 25000000 in\nrun_cmd Lean.Elab.Command.liftCoreM do\n  let env ← getEnv\n"
    if site=="erase":
        head += "open Lean Framework\n"
        old = part(source, "  let old := ", "  checkPass env [``generated]")
        uses = {"generated": "List.rec List.foldl.eq_2 List.replicate_succ' List.append_assoc",
                "public-lookup":"List.foldl_flip_cons_eq_append",
                "explicit":"fold List.rec"}
        need_law = n.names(uses[arm].split())
        extra = "" if arm=="public-lookup" else " ++ [``List.foldl_flip_cons_eq_append]"
        body = f"""  let blocked := old ++ {blocked(slot)}
  checkPass env [``{law}] (blocked{extra}) {need_law}
  let .thmInfo proof ← getConstInfo ``{op} | throwError "missing operation"
  unless Kernel.isDefEqGuarded env {{}} proof.type (← getConstInfo ``Erase.clearAll).type &&
      proof.value.equal (mkApp (mkConst ``realize) (mkConst ``{law})) do
    throwError "changed erase operation or law application"
  let .thmInfo main ← getConstInfo ``{root} | throwError "missing client"
  unless main.value.equal (mkApp (mkConst ``caller) (mkConst ``{op})) do
    throwError "changed erase client"
  checkPass env [``{root}] blocked
    [``caller,``{op},``realize,``{law},``model,``write,``newest,``image,``List.foldl_append,
     ``List.reverse_cons,``Buffer.implement,``target,``Erase.program]
  checkPass env [``witness] [``caller,``realize,``{law}] [``Library.Execution.witness]
  checkModules env [`LemmaCommon] (blocked ++ [``{law}]) [``realize,``caller,``write]
  checkModules env [`NumericInput] blocked [``{law},``{op},``{root}]
  checkModules env [`LemmaReject] [``Erase.clearAll,``Erase.oneMore]
    [``wrongOrientation,``spurious,``wrongInduction,``retain,``sameData,``oldStep,``bounded,``exactResult]
  checkPass env [``exactResult] [] [``{root},``witness]
"""
    else:
        head += "open Lean Framework.Segments\n"
        applied = part(source, "private def applied ", "set_option maxHeartbeats")
        head += "\n"+replace(applied, '  logInfo m!"{root} matches {old} by {fn} applied to {arg}"',
                            '  pure ()')
        old = part(source, "  let old := ", "  let hand :=")
        old += part(source, "  let reversePath := ", "  for (law,op,main,split,other)")
        uses = {"generated":"List.rec AuxiliaryCases.relink.eq_2 Shape.rows_append List.reverse_cons List.append_assoc",
                "public-lookup":"asFold push List.foldl_hom List.foldl_flip_cons_eq_append'",
                "explicit":"carry List.rec Shape.rows_append"}
        extra = "" if arm=="public-lookup" else " ++ [``List.foldl_hom, ``List.foldl_flip_cons_eq_append']"
        body = f"""  let blockers := old ++ {blocked(slot)}
  let blocked := blockers ++ [``middle,``strict,``rejectSpecialization,``stale,``ordered]
  let .thmInfo h ← getConstInfo ``{law} | throwError "missing selected helper"
  unless h.type.equal (mkConst ``Law) &&
      Kernel.isDefEqGuarded env {{}} h.type (← getConstInfo ``AuxiliaryChecksum.replay).type do
    throwError "changed lemma statement"
  checkPass env [``{law}] (blocked{extra}) {n.names(uses[arm].split())}
"""
        if site=="reverse":
            body += f"""  applied env ``{op} ``AuxiliaryReverse.operation ``realize ``{law}
  applied env ``{root} ``AuxiliaryReverse.client ``caller ``{op}
  checkPass env [``{op}] (blocked ++ [``splitCall,``caller]) (``{law} :: reversePath)
  checkPass env [``{root}] (blocked ++ [``splitCall,``InvariantList.invocation])
    ([``{op},``{law},``caller,``Library.IntList.Client.verify,``Library.IntList.linked] ++ reversePath)
"""
        else:
            body += f"""  applied env ``{op} ``AuxiliaryChecksum.client ``splitCall ``{law}
  checkPass env [``{op}] (blocked ++ [``caller,``realize,``AuxiliaryReverse.accumulate])
    (``{law} :: splitPath)
"""
        body += f"""  checkPass env [``caller,``realize,``splitCall] (blockers ++ [``{law}]) (reversePath ++ splitPath)
  checkModules env [`NumericInput] blocked [``{law},``{op},``{root}]
  checkModules env [`LemmaReject] blockers [``base,``step,``support,``repeatedChild,``middle,
    ``strict,``rejectSpecialization,``stale,``ordered]
  checkPass env [``strict] blockers [``{law}]
"""
    return head+check+old+body+"\nend "+namespace+"\n"


def archives(slot):
    modules = ["EraseHelperControls"]
    if slot["case"] == "erase":
        modules.extend(["EraseHelperLaw", "EraseHelperRun", "EraseHelperAudit"])
    else:
        modules.extend(["ChainCompare"+ARMS[slot["arm"]][2], "ChainCompareControls",
                        "ChainCompareRun", "ChainCompareAudit"])
    return [DIR+m+".lean" for m in modules]


def design(folder, slot, support=None):
    need(slot["row"] == "lemma" and slot["protocol"] == "compare" and
         slot["case"] in SITES and slot["arm"] in ARMS, "outside lemma series")
    graph, native = links.support() if support is None else support
    graph = graph.copy()
    erase = slot["case"] == "erase"
    texts = {"LemmaCommon": common()} if erase else {}
    texts.update({MEASURED: application(slot), "LemmaReject": controls(slot), AUDIT: audit(slot)})
    for m, text in texts.items():
        need(m not in graph, "flat projection collision")
        deps = re.findall(r"^import (\S+)$", text, re.M)
        graph[m] = dict(base=str(folder), path=str(folder/(m+".lean")), imports=deps, compile=True)
    case = links.restrict(AUDIT, graph, native)
    present = set(case["graph"])
    allowed = set() if erase else {"ChainCompareCaller", "ChainCompareLaw"}
    same(sorted(present & set(PINS)), sorted(allowed), "old or competing solution")
    for name in allowed:
        read(name)
        same(graph[name]["path"], DIR+name+".lean", "support source")
    same(sorted(case["native"]), ["Program"] if erase else ["RecurrenceSource"], "native roster")
    order = case["order"]
    same([m for m in order if m in texts], list(texts), "projection order")
    positive = set(links.restrict(MEASURED, graph, native)["graph"])
    need(not positive.intersection({"LemmaReject", AUDIT, "ConditionsLoop", links.WITNESS}),
         "control visible to positive method")
    need(order[-1] == AUDIT and ("ConditionsLoop" in order) == erase, "control support")
    return texts, case


def inputs(case, slot, texts):
    generated = {case["graph"][m]["path"] for m in texts}
    active = set(links.inputs(case))-generated
    need(not active.intersection(archives(slot)), "projected source also active")
    return sorted(active | set(archives(slot)) |
                  {SELF, n.SELF, j.SELF, BASE+"b1_order.py", BASE+"b1_coverage.py", "scripts/framework_measure.py"})


def sources(slots):
    roster(slots)
    files, support = set(), links.support()
    for slot in slots:
        texts, case = design(ROOT, slot, support)
        files.update(inputs(case, slot, texts))
    return sorted(files)


def location(root, src):
    j.location(root, src)
    same(str(Path(__file__).resolve()), str(ROOT/SELF), "installed lemma controller")
    same(src["files"][SELF]["sha256"], digest(ROOT/SELF), "controller revision")


def command(root, src, slot, system):
    out = "lemma-"+slot["slot"]
    folder = root/out
    work = folder/"trial/objects"
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    argv = [system["tools"]["lean"]["path"], "-j1", "-R", str(folder), "-o",
            str(work/(MEASURED+".olean")), str(folder/(MEASURED+".lean"))]
    return dict(keys=["slot/"+slot["slot"]], output=out, revision=src["commit"],
                policy=key([spec]), lane="serial", condition=None, argv=argv, env=replay.env(work,system))


def bind(root, src, slot):
    location(root, src)
    same(slot, base_slots(cov.policies()[1])["slot/"+slot["slot"]], "unapproved lemma slot")
    return command(root, src, slot, n.environment())


def proposals(root, src, slots, routes, matrix, system):
    base = base_slots(matrix)
    subset = {k:s for k,s in slots.items() if s["row"] == "lemma"}
    same([k for k,s in subset.items() if s["protocol"]=="compare"], list(base), "lemma roster")
    jobs, missing, wave = {}, {}, 0
    for k,s in subset.items():
        if s["protocol"] != "compare":
            missing[k] = "no lemma promotion recipe"
            continue
        same(s, base[k], "base lemma slot")
        job = command(root, src, s, system)
        if routes is not None:
            route = routes[k]
            same([route[f] for f in ("command","output","ordinal")],
                 [key(job),job["output"],0], "approved lemma command")
            need(wave < intval(route["wave"], 1), "serial comparison order")
            wave = route["wave"]
        jobs[k] = job
    return jobs, missing


def project(root, src, slots, routes=None):
    location(root, src)
    return proposals(root, src, slots, routes, cov.policies()[1], n.environment())


def approved(release, snapshot, plan, review, pin, root):
    routes = dict(cov.check(release,snapshot,plan,review,pin)["final"])
    lock = cov.read(review,pin)
    src = cov.read(snapshot,lock["snapshot"])["source"]
    _, matrix, panel = cov.policies()
    slots, _ = cov.inventory(matrix,panel,lock["decisions"])
    return src, *project(root,src,slots,routes)


def marker(slot, lines):
    """The measured command prints exactly one final assumption report.
    Search must additionally expose the actual existing conjecture and every
    rejected and unused candidate. Search alone gives no use credit.
    """
    expect = ns(slot)+names(slot)[2]
    same(lines[-1:], [f"'{expect}' depends on axioms: [propext, Classical.choice, Quot.sound]"],
         "measured assumption report")
    helper = None
    if slot["arm"] == "generated":
        helper = j.auxiliary("erase" if slot["case"]=="erase" else "reverse", lines[:-1])
    else:
        same(len(lines),1,"unexpected query diagnostic")
    fallback = None
    if slot["arm"]=="public-lookup":
        fallback = "authored List rewrite" if slot["case"]=="erase" else "authored asFold induction and List homomorphism"
    return dict(checked=expect, helper=helper, lookupFallback=fallback)


def check_report(module, lines):
    if module == "LemmaCommon":
        same(" ".join(" ".join(lines).split()), "auxiliary public reuse [List.reverse_cons, List.foldl_append]",
             "common point update")
    elif module == "LemmaReject":
        same(lines, ["lemma controls checked rewrite cycle"], "rewrite cycle control")
    else:
        same([module,lines], [AUDIT,[]], "silent proof audit")


def partitions(case, texts, slot, costs):
    """Count projected inputs once. Archive, selected proof and control are disjoint."""
    files = costs.pop("wholeFiles").copy()
    archive = {p:files.pop(p) for p in archives(slot)}
    order = case["order"]
    split = order.index(MEASURED)
    parts = {}
    for title, names_ in [("support", sorted(set(case["graph"])-set(order))),
                          ("prerequisite",order[:split]), ("controlSupport",order[split+1:])]:
        parts[title] = {case["graph"][m]["path"]: files.pop(case["graph"][m]["path"])
                        for m in names_ if m not in texts and m not in case["native"]}
    parts["nativeInputs"] = {p:files.pop(p) for p in list(files) if p.endswith((".cpp",".hpp"))}
    need(not any(p.endswith(".lean") for p in files if p not in catalog.TOOLS), "unclassified proof input")
    costs.update(toolRoster=files, active=parts, archiveOnly=archive)
    roles = {MEASURED:"selectedLawAndConsumer", "LemmaReject":"controls", AUDIT:"audit",
             "LemmaCommon":"sharedEraseProof"}
    costs["projectionRoles"] = {m:roles[m] for m in texts}
    return costs


# Retain the B1 single-slot observation protocol. The stage generator, replay,
# status reader and timing partition are shared with the numeric controllers.
def setup(root, src, slot, job):
    """Rebuild and pin the selected case at both ends of the observation."""
    same(job, bind(root, src, slot), "approved lemma job")
    folder = root/job["output"]
    texts, case = design(folder, slot)
    files = {}
    for f in inputs(case, slot, texts):
        p = ROOT/f
        need(p.resolve() == p and p.is_relative_to(ROOT), "indirect source " + f)
        files[f] = digest(p)
        same(files[f], src["files"][f]["sha256"], "snapshot source " + f)
    system = n.environment()
    for tool in system["tools"].values():
        tool["sha256"] = digest(Path(tool["path"]).resolve(strict=True))
    for path in system["roots"]:
        base = Path(path)
        need(base.is_dir() and not any(os.path.lexists(base/catalog.obj(m)) for m in case["graph"]),
             "external module shadowing")
    pins = replay.support_pins(dict(cases={"lemma":case}))
    generated = {m:cov.digest(text.encode()) for m,text in texts.items()}
    return folder, texts, dict(case=case, files=files, generated=generated, limits=CAP,
                               system=system, pins=pins)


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
            observed = marker(slot, log.read_text().splitlines())
        if tag.startswith("compile-") and tag[8:] in texts and tag[8:] != MEASURED:
            check_report(tag[8:], log.read_text().splitlines())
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
    ep = endpoints(slot)
    same(list(ep), slot["replay"], "ordered proof roles")
    prices = partitions(ctx["case"], texts, slot, n.costs(ctx,folder,texts))
    return dict(schema=SCHEMA, scope="lemma-projection", review=pin, command=key(job), slot=slot,
                routedSource=archives(slot), projections=ctx["generated"],
                context=key(ctx), sealed=manifest, inspected=key(inspected), startNs=start, endNs=end, events=events,
                elapsed=j.summarize(rows,start,end), prices=prices, endpoints=ep, observed=observed, missingRoles=[])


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
    same(data,summary,"lemma receipt")
    same(setup(root,src,slot,job)[2],ctx,"inputs changed while reading")
    same(digest(path),before["sha256"],"unstable receipt")
    return dict(status="lemma-projection", acceptance=False, newBodyCredits=0, observation=before["sha256"],
                **{f:summary[f] for f in ("slot","elapsed","prices","endpoints","observed",
                                          "routedSource","projections","missingRoles")})
