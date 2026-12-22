"""Public source transitions and actual proof dependency audits. Never launches a child."""

from hashlib import sha256
from pathlib import Path
import json
import re
import b1_versions as versions
from b1_versions import TICK

ROW = "invalidation"
ARMS = "fresh span declaration effect".split()
HISTORIES = ["independent", "chronological"]
SUBSTITUTES = ["valid-substitute", "broken-substitute"]
EDIT = {
    "edit-a": "rename-binder move-site same-signature-operator reachable-definition different-import "
              "different-instance different-attribute flags transitive-include".split() + SUBSTITUTES,
    "edit-b": "rename-binder move-site add-local-and-charge change-layout change-destructor-or-exception "
              "transitive-include".split() + SUBSTITUTES,
}
CONTROLS = ["revalidation:" + c for c in ("stale-import", "newly-preferred-rule", "toolchain-identity",
                                          "same-type-changed-body", "missing-negative-lookup")]
REPLAY = "operation revalidate parent client link".split()
CHARGE = "receipts policy dependencies negative-lookups".split()


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def digest(data):
    return sha256(data).hexdigest()


def key(x):
    return digest(encode(x))


def same(a, b, what):
    need(encode(a) == encode(b), "different " + what)


def pin(x):
    need(type(x) is str and re.fullmatch("[0-9a-f]{64}", x), "SHA-256 required")
    return x


def scope(matrix, slots, revision, routes=None):
    """Use b1_coverage.inventory and, optionally, the complete coverage.check route table."""
    row, = [r for r in matrix["rows"] if r["id"] == ROW]
    same([row[k] for k in ("phase", "kind", "input", "mode", "protocol", "applications",
                            "arms", "histories", "edits", "controls", "charge", "replay")],
         [11, "mechanism", "domain-assisted", "incremental", "ordered", list(EDIT),
          ARMS, HISTORIES, EDIT, CONTROLS, CHARGE, REPLAY], "invalidation policy")
    same(matrix["protocols"]["ordered"], dict(repeats=1, order="manifest", lane="serial"), "order")
    need(re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", revision), "revision")
    keys = [k for k, s in slots.items() if s["row"] == ROW]
    roles = []
    last, outputs, commands = 0, set(), set()
    for case, edits in EDIT.items():
        same(matrix["cases"][case]["cohort"], "maintenance", "case scope")
        for history in HISTORIES:
            previous = {}
            for i, edit in enumerate(edits):
                for order, arm in enumerate(ARMS):
                    identity = dict(row=ROW, case=case, edit=edit, history=history, size=None,
                                    trial=1, protocol="ordered", arm=arm, order=order, output="first")
                    k = "slot/" + key(identity)
                    slot = dict(**identity, slot=k[5:], controls=CONTROLS, replay=REPLAY, lane="serial",
                                policy=key(row), cohort="maintenance", condition=None, input=row["input"])
                    same(slots.get(k), slot, "slot " + k)
                    # The reader compares siblings after execution. No sibling is an arm input.
                    if not order:
                        comparison = k
                    predecessor = previous.get(arm) if history == "chronological" else None
                    previous[arm] = k
                    fields = dict(policy=key(slot), lane="serial", revision=revision)
                    reservation = dict(keys=[k], revision=revision, policy=key([fields]),
                                       lane="serial", condition=None)
                    role = dict(key=k, slot=slot, reservation=reservation, charge=CHARGE,
                                ordinal=i, predecessor=predecessor, comparator=comparison)
                    if routes is not None:
                        r = routes[k]
                        need(r["kind"] in ("driver", "additional") and type(r["ordinal"]) is int and
                             r["ordinal"] == 0 and type(r["wave"]) is int and r["wave"] > last,
                             "serial owner")
                        need(r["output"] not in outputs and pin(r["command"]) not in commands, "shared role")
                        outputs.add(r["output"])
                        commands.add(r["command"])
                        last = r["wave"]
                        role["reviewedRoute"] = r
                    roles.append(role)
    same(keys, [r["key"] for r in roles], "manifest sequence")
    if routes is not None:
        need(last < routes["checkpoint-11"]["wave"], "late invalidation")
    return dict(schema="theseus.b1-invalidation-scope/1", roles=roles, bound=[],
                status="planning-only", acceptance=False)


def paths(unit, files):
    """Replay quote-include precedence, keeping every failed lookup in order."""
    visited, probes = [], []
    def visit(name):
        need(name in files and name not in visited, "missing or repeated input " + name)
        visited.append(name)
        for directive in files[name].splitlines():
            code = directive.strip()
            if not code.startswith("#") or code == "#pragma once":
                continue
            match = re.fullmatch(r'#include "([a-z_]+\.hpp)"', code)
            need(match, "unreviewed directive")
            for root in dict.fromkeys([name.rsplit("/",1)[0], *unit["roots"]]):
                entry = root + "/" + match[1]
                probes.append([name, entry, entry in files])
                if entry in files:
                    visit(entry)
                    break
            else:
                raise ValueError("unresolved include")
    visit(unit["source"])
    same(visited, unit["order"], "source closure")
    same(probes, unit["probes"], "ordered include probes")
    same({p:digest(files[p].encode()) for p in visited}, unit["digests"], "effective source digests")
    return probes


def plan(src, matrix, slots, files, routes=None):
    """Materialize the chronological predecessors independently for every arm."""
    scope_ = scope(matrix, slots, src["commit"], routes)
    generated = iter(versions.generate(files, src, matrix))
    def consume(case,h,seq,previous):
        item = next(generated)
        same([item["case"],item["history"],item["edits"],item["predecessor"]],
             [case,h,seq,previous], "source history")
        side = case[-1].upper()
        units = item["translations"]
        same([u["module"] for u in units],["Inv"+side,"InvAB","InvBA"],"unit order")
        for u in units:
            paths(u,item["files"])
        parent = "examples/deterministic"
        expected = [parent+"/a"] if side=="A" else [parent+"/b"]
        if side=="A" and "flags" not in seq:
            expected.insert(0,parent)
        same(units[0]["roots"],expected,"side roots")
        for unit, sub in zip(units[1:],("ab","ba"),strict=True):
            same(unit["roots"],[parent+"/"+sub,parent,parent+"/a",parent+"/b"], "joint roots")
        effective = [r.removeprefix(parent).lstrip("/") for r in expected]
        policy = {k:k in seq for k in ("different-import","different-attribute","different-instance")}
        same(item["policy"],policy,"effective Lean options")
        same(item["input"],key(dict(files=item["files"],roots=effective,policy=policy)),"version")
        need(item["input"] != previous, "unchanged input")
        return item

    inputs, seeds = {}, {}
    for case, edits in EDIT.items():
        for h in HISTORIES:
            base = consume(case,h,[],None)
            same(base["files"],files,"initial headers")
            seeds[case,h] = base
            prev = base
            for index, change in enumerate(edits):
                cumulative = h == "chronological"
                seq = edits[:index+1] if cumulative else [change]
                parent = prev if cumulative else base
                item = consume(case,h,seq,parent["input"])
                touched = [p for p in files if item["files"][p] != parent["files"][p]]
                file = None
                if case=="edit-b":
                    file = "b/owner.hpp"
                elif change in ("transitive-include", *SUBSTITUTES):
                    file = "a/accumulator.hpp"
                elif change not in {"flags",*item["policy"]}:
                    file = "count.hpp"
                same(touched,["examples/deterministic/"+file] if file else [],"edit footprint")
                inputs[case,h,change] = item
                prev = item
    need(next(generated,None) is None, "unexpected version")
    state = {}
    for entry in scope_["roles"]:
        s = entry["slot"]
        pair = s["case"],s["history"]
        record = inputs[*pair,s["edit"]]
        prev = entry["predecessor"]
        before = state[prev] if prev else seeds[pair]["input"]
        same(record["predecessor"],before,"wrong arm predecessor")
        state[entry["key"]] = record["input"]
        same(state[entry["comparator"]],record["input"],"changed comparison input")
        entry.update(before=before, after=record["input"])
    return scope_, seeds, inputs


def native_text(unit, text, files):
    """Check the expected provenance envelope. The importer must also check the full term."""
    return translation_envelope(unit, text, files, "Pair.inv" + unit["module"].removeprefix("Inv"))


def translation_envelope(unit, text, files, symbol):
    """The operation chooses the symbol independently of the emitted Lean source."""
    paths(unit,files)
    name = unit["program"]
    same(name,symbol,"symbol")
    marker = f"def {name} : Theseus.Program :=\n"
    signature = f"\ndef {name}_declarations : Theseus.Declarations {name} :=\n  ⟨"
    need(text.count(marker)==1 and text.count(signature)==1 and text.endswith("⟩\n"),"program identity")
    header, payload = text.split(marker)
    body, labels = payload.split(signature)
    need(body.startswith("{ funcs :=") and "\n  records :=" in body, "missing program")
    flags = ("-x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors "
             "-ffp-contract=off -fno-color-diagnostics" + "".join(" -I"+r for r in unit["roots"]))
    declarations = digest(labels[:-2].encode())
    expected = ["import Theseus.Declarations", "", "-- Generated by theseus import",
                "-- Clang Ubuntu clang version 22.1.2 (1ubuntu1)", "-- Flags "+flags,
                "-- Declarations SHA256 "+declarations,
                *["-- "+p+" SHA256 "+unit["digests"][p] for p in unit["order"]]]
    same(header,"\n".join(expected)+"\n","translation provenance")
    return dict(program=name,source=digest(text.encode()),declarations=declarations,body=digest(body.encode()))


BAD_GETTERS = {"transitive-include", "broken-substitute"}


def counterexample(case):
    """Check the live failure separately from the two-read client, per compilation unit."""
    side = case["case"][-1].upper()
    units = [side, "AB", "BA"]
    names = [m for m in case["importOrder"] if m != "InvPolicyAudit"]
    modules = "[" + ",".join(chr(96) + m for m in names) + "]"

    def refs(values):
        return "[" + ",".join(TICK + name for name in values) + "]"

    checks = []
    for unit in units:
        head = "Ordered.At" + unit + "."
        blocked = ["Ordered.At" + other + "." + key for other in units if other != unit
                   for key in ("bad", "changedClient", "disagreement", "layout", "names", "refuse")]
        bound = ["observe", "different", "attempt", "selectedRead", "lookup"]
        required = [head + "bad", "Pair.inv" + unit, "Method.observe"]
        if unit == side:
            required.extend(bound)
        else:
            blocked.extend(bound)
        if side == "A" and case["getter"] == "transitive-include":
            required.append("Eval.add")
        for target, path in [
            ("disagreement", ["Ordered.specific", "Ordered.inputs", "Ordered.live", "Ordered.ready"]),
            ("changedClient", ["Ordered.twice", "Maintenance.twice", "Ordered.read", "Ordered.preserve"]),
        ]:
            checks.append(f"  checkPass env {refs([head + target])} {refs(blocked)} {refs(required + path)}")
    need_names = [x for group in roots(case).values() for x in group]
    return f"""import InvNegative
import tests.framework.AuditModules

namespace Version
open Theseus Theseus.Tests Theseus.Library Theseus.Logic Lean
set_option maxHeartbeats 24000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env {modules} [] {refs(need_names)}
{chr(10).join(checks)}
end Version
"""


def direct_stale(case):
    """A decision about the original policy and layout, before inspecting generated evidence."""
    return bool(set(case["edits"]) & {
        "different-import", "different-instance", "different-attribute",
        "change-layout", "change-destructor-or-exception"})


def current_evidence(case):
    side = case["case"][-1].upper()
    wide, stale = case["wide"], direct_stale(case)
    units = [side, "AB", "BA"]
    names = ["GetterPlan"] + [m for m in case["importOrder"] if m != "InvPolicyAudit"]
    modules = "[" + ",".join(chr(96) + m for m in names) + "]"

    def refs(values):
        return "[" + ",".join(TICK + name for name in values) + "]"

    def check(target, blocked, needed):
        return f"  checkPass env {refs([target])} {refs(blocked)} {refs(needed)}"

    checks = []
    carried = ["GetterPlan.carry", "GetterPlan.source" + side, "Plan.Checked.use",
               "Plan.Checked.revalidate", "Plan.coverage", "Observers.Selected.observe"]
    direct = ["lookup", "observe", "attempt", "selectedRead"]
    for unit in units:
        ordered = unit != side or wide
        head = "Ordered.At" + unit + "." if ordered else ""
        target = head + "link"
        blocked = ["Ordered.At" + x + ".link" for x in units[1:] if x != unit] + carried[:3]
        required = ["Pair.inv" + unit, "Maintenance.twice", "Method.observe"]
        if ordered:
            required.extend([head + "run", "Ordered.twice", "Ordered.indexed"])
        if unit == side:
            required.extend(direct + ([] if wide else ["method"]))
        else:
            blocked.extend(direct)
        checks.append(check(target, blocked, required))
    if not stale:
        checks.append(check("Current.retained", direct + ["link", "method"],
                            ["Pair.inv" + side, "Maintenance.twice", "Current.matching",
                             "Current.recovered", *carried]))
    elif not wide:
        why = "stalePolicy" if any(case["policy"].values()) else "staleLifetime"
        checks.append(check("Current.invalid", carried[:3], ["GetterPlan." + why]))
    for name, source in [("changedKey", "staleBody"), ("nowPresent", "staleAbsent"),
                         ("changedTable", "stalePolicy")]:
        checks.append(check("Current." + name, carried[:3], ["GetterPlan." + source]))
    need_names = [x for group in roots(case).values() for x in group]
    return f"""import InvAudit
import tests.framework.AuditModules

namespace Version
open Theseus Theseus.Tests Theseus.Library Theseus.Logic Theseus.Framework.Revalidate Lean
set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env {modules} [] {refs(need_names)}
{chr(10).join(checks)}
end Version
"""


def evidence(case):
    """Read the actual application graph, including opaque proofs and generated support."""
    if case["getter"] == "original" and case["edits"]:
        return current_evidence(case)
    if case["getter"] in BAD_GETTERS:
        return counterexample(case)
    need(case["getter"] == "valid-substitute", "unsupported getter evidence")
    side = case["case"][-1].upper()
    wide = case["wide"]
    names = ["Inv" + side, "InvAB", "InvBA", "InvBinding", "InvRead", "InvPolicy", "InvLink",
             "InvOrders", "InvResolution"]
    if case["policy"]["different-import"]:
        names.append("InvImport")
    # InvPolicyAudit consists of run_cmd checks. It exports no declarations.
    required = ["current", "binders", "replaced", "viaInstance", "selectedRead", "attempt", "resolved",
                "lookup", "observe", "rejectOld", "Ordered.indexed", "Ordered.twice"]
    required.extend(["operatorBinding", "currentHit"] if side == "A" else ["lifetimeBinding", "currentTail"])
    evaluation = ["Eval.add"] if side == "A" else ["Eval.dereference", "cellAddress", "cellDesignate"]
    links = [side, "AB", "BA"]
    def refs(values):
        return "[" + ",".join(TICK + name for name in values) + "]"
    checks = []
    for unit in links:
        ordered = unit != side or wide
        head = "Ordered.At" + unit + "." if ordered else ""
        target = head + "link"
        blocked = ["Ordered.At" + x + ".link" for x in links[1:] if x != unit]
        if unit != side:
            blocked.extend(["observe", "attempt", "Version.link"] if not wide else ["observe", "attempt"])
        deps = ["Pair.inv" + unit, "Maintenance.twice", "Method.observe", *evaluation]
        if ordered:
            deps.extend(["Ordered.indexed", "Ordered.twice", head+"run"])
            required.extend([head+k for k in ("layout", "refuse", "run")])
        if unit == side:
            deps.extend(["lookup", "observe", "attempt", "selectedRead"])
            if not wide:
                deps.append("method")
        required.append(target)
        checks.append(f"  checkPass env {refs([target])} {refs(blocked)} {refs(deps)}")
    if case["policy"]["different-attribute"]:
        checks.append("  checkPass env [TICKresolved] [TICKviaInstance] [TICKselectedRead]".replace("TICK", TICK))
    else:
        checks.append("  checkPass env [TICKresolved] [] [TICKviaInstance]".replace("TICK", TICK))
    modules = "[" + ",".join(chr(96)+m for m in names) + "]"
    return f"""import InvResolution
import tests.framework.AuditModules

namespace Version
open Theseus Theseus.Tests Theseus.Library Theseus.Logic Lean
set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env {modules} [] {refs(required)}
{chr(10).join(checks)}
end Version
"""


def roots(case):
    """Exact local reports, in compilation order, for the supported getters."""
    need(case["edits"] and case["getter"] in BAD_GETTERS | {"valid-substitute", "original"},
         "unsupported proof roster")
    a = case["case"] == "edit-a"
    wide = case["wide"]
    result = {m:[] for m in case["importOrder"] + ["InvEvidence"]}
    if case["getter"] == "original":
        result["InvBinding"] = ["current", "binders", *(["operatorBinding", "currentHit"] if a else
                                 ["lifetimeBinding", "currentTail"])]
        result["InvRead"] = ["selectedRead"]
        result["InvPolicy"] = ["viaInstance", "attempt"]
        result["InvLink"] = ["lookup", "observe"] + (["rejectOld"] if wide else ["bound", "method", "link"])
        result["InvOrders"] = ["Ordered.indexed", "Ordered.twice"]
        for unit in (["B"] if wide else []) + ["AB", "BA"]:
            result["InvOrders"].extend(f"Ordered.At{unit}.{k}" for k in ("layout", "run", "link"))
        result["InvCurrent"] = ["Current." + k for k in ["winner", "absent", "nowPresent", "changedKey",
            "changedTable", *(["invalid"] if direct_stale(case) else ["matching", "recovered", "retained"])]]
        result["InvAudit"] = ["Current.actualOrder", "Current.layoutRead",
                              "Current.layoutReject" if wide else "Current.sameBody"]
        if any(case["policy"].values()):
            result["InvAudit"].append("Current.changedOrder")
        return {m: ["Version." + x for x in names] for m, names in result.items()}
    if case["getter"] in BAD_GETTERS:
        result["InvBinding"] = ["current", "binders", *(["operatorBinding", "currentHit"] if a else
                                 ["lifetimeBinding", "currentTail"])]
        result["InvRead"] = ["selectedRead"]
        result["InvPolicy"] = ["viaInstance", "attempt"]
        result["InvLink"] = ["lookup", "observe", "rejectOld", "different"]
        result["InvNegative"] = ["Ordered." + k for k in (
            "inputs", "issued", "live", "ready", "wrongTicket", "specific", "twice")]
        for unit in ("A" if a else "B", "AB", "BA"):
            result["InvNegative"].extend(f"Ordered.At{unit}.{k}" for k in (
                "layout", "refuse", "bad", "disagreement", "changedClient"))
        return {m: ["Version." + x for x in names] for m, names in result.items()}
    result["InvBinding"] = ["current","binders",*(["operatorBinding","currentHit"] if a else
                             ["lifetimeBinding","currentTail"]),"replaced"]
    result["InvRead"] = ([] if a else ["cellAddress","cellDesignate"]) + ["selectedRead"]
    result["InvPolicy"] = ["viaInstance","attempt"]
    result["InvLink"] = ["lookup","observe","rejectOld"] + ([] if wide else ["method","link"])
    result["InvOrders"] = ["Ordered.indexed","Ordered.twice"]
    for unit in (["B"] if wide else []) + ["AB","BA"]:
        result["InvOrders"].extend(f"Ordered.At{unit}.{n}" for n in ("layout","refuse","run","link"))
    result["InvResolution"] = ["resolved"]
    return {m:["Version."+x for x in names] for m,names in result.items()}


def diagnostic(case, module, raw):
    info = json.loads(raw)
    same(json.dumps(info,sort_keys=True,separators=(",",":"),ensure_ascii=False),raw,"probe encoding")
    a = case["case"] == "edit-a"
    path = "a/accumulator.hpp" if a else "b/owner.hpp"
    file = "examples/deterministic/" + path
    lines = case["files"][file].splitlines()
    at = case["getterLine"]
    need(0 < at <= len(lines), "getter line")
    match = re.fullmatch(r" *int\*? get\(\) const noexcept \{ return +([^ ;][^;]*); *\}", lines[at-1])
    need(match is not None, "unsupported getter site")
    site = f"{file}:{at}:{match.start(1)+1}"
    direct = module=="InvResolution" and case["policy"]["different-attribute"]
    status = "closed" if direct else "open"
    first = None if direct else info["first"]
    if not direct:
        if module == "InvPolicy":
            same(first, "ReadVC", "abbreviation probe")
        else:
            need(first.startswith("Eval Pair.inv"+("A" if a else "B")+" exp (Method.body ") and
                 first.count("Method.body ")==2,"expanded obligation")
    expected = dict(schema="theseus.vc-diagnostic/1",status=status,proof="probe",site=site,
                    rule="Version.selectedRead" if direct else None,first=first,
                    cause="none" if direct else "no-applicable-rule",obligation=status,
                    refutation=False,extraneous=0,residuals=0 if direct else 1)
    same(info,expected,"rule observation")
    return expected


def output(case, module, text):
    report = roots(case)[module]
    lines = text.splitlines()
    if module == "InvCurrent":
        cfg = case["policy"]
        instances = ["(Version.fallback, 100)"]
        if cfg["different-import"]:
            instances.insert(0, "(Version.importedRead, 900)")
        if cfg["different-instance"]:
            instances.insert(0, "(Version.localRead, 10000)")
        rules = "[Version.selectedRead]" if cfg["different-attribute"] else "[]"
        prefix = f"getter rules {rules} before instances ["
        # Lean can wrap its list of candidates. Accept only a wrap after a comma.
        count = len(lines) - len(report)
        need(1 <= count <= len(instances), "missing current policy")
        same("\n".join(lines[:count]).replace(",\n ", ", "), prefix + ", ".join(instances) + "]",
             "current rule or instance order")
        del lines[:count]
    if module == "InvAudit":
        expected = "Version.Current.retained" if not direct_stale(case) else (
            "Version.Ordered.AtB.link" if case["wide"] else "Version.link")
        need(lines and lines.pop() == "checked getter route " + expected, "wrong getter route")
    need(len(lines)==len(report)+{"InvPolicy":2,"InvResolution":1}.get(module,0),"output length "+module)
    probe = None
    if module == "InvPolicy":
        cfg = case["policy"]
        provider = "localRead" if cfg["different-instance"] else (
            "importedRead" if cfg["different-import"] else "fallback")
        rules = "[Version.selectedRead]" if cfg["different-attribute"] else "[]"
        same(lines.pop(0),f"getter provider {provider} with rules {rules}","provider and rule priority")
    if module in ("InvPolicy","InvResolution"):
        probe = diagnostic(case,module,lines.pop(0))
    same(lines,[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in report],
         "assumptions or roots "+module)
    return dict(roots=report,probe=probe)


def stage(case, folder):
    """Write only the selected inputs. No installed objects, receipts or private paths."""
    need(folder.is_absolute() and folder.resolve()==folder and not folder.is_relative_to(Path.cwd()),
         "use a new absolute external directory")
    sources = {m+".lean":case["lean"][m+".lean"] for m in case["importOrder"] if m+".lean" in case["lean"]}
    sources["InvEvidence.lean"] = evidence(case)
    folder.mkdir(mode=0o700)
    for rel, text in {**case["files"],**sources}.items():
        p = folder/rel
        need(p.is_relative_to(folder) and ".." not in p.parts and p.resolve()==p, "staging path")
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open("xb") as out:
            out.write(text.encode())
    return list(roots(case))


def recipe(case, folder, tools):
    """The importer runs under the staged include tree. The caller owns the environment."""
    for unit in case["translations"]:
        mod = unit["module"]
        inc = [part for root in unit["roots"] for part in ("--include",root)]
        argv = [tools["importer"], "import",unit["source"],str(folder/(mod+".lean")),
                "--name",unit["program"],"--library","--declarations",*inc]
        yield "write-"+mod, [*argv,"--write"]
        yield "read-"+mod,argv
    for mod in roots(case):
        yield mod, [tools["lean"],"-j1","-DElab.async=false","-R",str(folder),
                    "-o",str(folder/(mod+".olean")),str(folder/(mod+".lean"))]
    yield "kernel", [tools["checker"],"-v",*roots(case)]
