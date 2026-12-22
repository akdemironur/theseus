"""Check the frozen invocation roles against both worker graphs and their input records."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import os
import re

from probe import (ARMS, scope_mode, select_scope, DIRECTORY, HERE, JOBS, PREFIX, ROOT, check, digest, layout,
                   module_command, pinned_lean, read, workers, write)
from framework_surface import (FORBIDDEN, TOKEN, close, hook_sites, inspect_rule, scan,
                               segment, strip_comments, support)

ROLES = dict(caller="open caller", selected="selection", body="operation proof",
             linked="header link", lookup="executable lookup", witness="reachability",
             installed="provider assembly", verified="universal result",
             safe="adequacy", outcome="exact outcome")
# The five statement profiles are independent of job-generated declaration lists.
CASES = {
    "award": ("Award", "specification-only", 180, 42, "_Z5awardRi",
              "Theseus.Library.Tutorial.program", "Theseus.Library.Tutorial.library"),
    "erase": ("Erase", "domain-assisted", 400, 17, "_Z9clear_allPii",
              "InvokeCases.erase", "InvokeCases.erase"),
    "queue": ("Queue", "domain-assisted", 1200, 0, "Library.Queue.pushName",
              "Theseus.Library.Queue.clientA", "Theseus.Library.Queue.library"),
    "unique": ("Unique", "domain-assisted", 1200, 20, "Library.Unique.releaseName",
               "Theseus.Library.Unique.programB", "Theseus.Library.Unique.library"),
    "combined": ("CombinedAB", "contract-only", 512, 7, "main", "Pair.clientAB", "Pair.ab"),
}
BOUNDED = "Theseus.Applications.Bounded."
OWNER = "Theseus.Applications.Owner."
OWNING = "Theseus.Applications.Owning."
INSTANCE = BOUNDED + "instInterfaceSpecListIntPublicAPI"
OPERATIONS = [OWNING + s for s in "resetNull resetNew assign self read get take move fresh empty".split()]
PROVIDERS = {
    "queue": [BOUNDED + n for n in ("construct", "pop", "size", "destroy")],
    "unique": [OWNER + n for n in ("empty", "adopt", "move", "observe", "replaceWith",
                                    "assign", "selfAssign", "destroy")],
    "combined": ["Combined.Install.specAB", "Combined.Install.lifeAB", "@Combined.Install.stableAB",
                 "Eq.refl Combined.Install.lifeAB.installed.blocks[0]?",
                 "Eq.refl Combined.Install.lifeAB.installed.constantFloor",
                 "Owner.Native.combinedAB.ops", "Combined.Install.active Owner.Native.abIds.field",
                 "Combined.Install.destroyAB", "Combined.Install.declareAB"],
}
OLD = {
    "award": {"Theseus.Library.Tutorial." + x for x in ("implementation", "verified", "exact_result", "witness")},
    "erase": {"Theseus.Tests.Conditions", "Theseus.Tests.Loop"},
    "queue": {BOUNDED + x for x in ("implementation", "certified", "push", "accept", "full", "callerA")} |
             {"Theseus.Library.Queue.witnessA", "Theseus.Library.Queue.exactA"},
    "unique": {OWNER + "implementation", OWNER + "giveUp", OWNING + "callerB",
               "Theseus.Library.Unique.witnessB", "Theseus.Library.Unique.exactB"},
    "combined": {"Combined.verify", "Combined.Native.clientAB", "Combined.Install.completeAB",
                 "Combined.Install.verifiedAB", "Combined.exactAB", "Combined.Reachable",
                 "Owner.Client.transferMain", "Accumulator.Client.verify", "Pair.clientBA", "Pair.ba"},
}
WITNESS = "Theseus.Library.Execution.witness"
PROFILE = "acbce9e183c268c3d351a83d626472fb7f5bdeef0537024bad9b9772c664c526"
PUBLIC_AB = set("OwnerPublic OwnerClient OwnerLifetime AccumulatorPublic AccumulatorClient "
                "CombinedClient AB BA ClientAB ClientBA CombinedBindings".split())
SCOPE_AB = PUBLIC_AB | {"DerivedShape", "PairedPublic"}
DERIVED = {"DerivedShape": "tests/framework/derived/DerivedShape.lean"}
DERIVED.update({n: "tests/framework/derived/owners/" + n + ".lean" for n in
    "OuterBinding OuterLife OuterMap OuterRetire PairedBinding PairedFacts PairedIssue PairedProvider "
    "PairedPublic PairedStart".split()})
INSTALL_AB = SCOPE_AB | set(DERIVED) | set(
    "A Accumulator AccumulatorLifetime AccumulatorMethods AdvanceRegion Alternative B ClientRecoverB "
    "ClientRefuseA ClientRefuseAlternative ClientStepA ClientStepAlternative ClientTransferB CombinedMethods "
    "DestroyRegion LinkedShift OwnerBindings OwnerDestroy OwnerInstall OwnerProvider OwnerSingle OwnerTransfer "
    "PairBindings Replace Reset Shift TransportSource TransportWitness Transported".split())
AB_MACROS = {
    "OuterBinding": "ProjectedScope.Outer._aux_OuterBinding___macroRules_ProjectedScope_Outer_termCpp_lifetime____1",
    "PairedBinding": "DerivedPair.Shape._aux_PairedBinding___macroRules_DerivedPair_Shape_termCpp_provision____1",
}
NATIVE = set("A AB Alternative B BA ClientAB ClientBA ClientRecoverB ClientRefuseA "
             "ClientRefuseAlternative ClientStepA ClientStepAlternative ClientTransferB EraseInput".split())
RADIX = "Theseus.Framework."
INVOCATION = re.compile(r"^cpp_(invoke|install) (\w+) [^\n]+(?:\n +[^\n]+)*", re.M)


def activate():
    select_scope()
    PROVIDERS["combined"] = ["Combined.Install.specAB", "Outer.lifeAB", "@Outer.stableAB", "Outer.zeroAB",
                 "Eq.refl Outer.lifeAB.installed.constantFloor",
                 "Owner.Native.combinedAB.ops", "Combined.Install.active Owner.Native.abIds.field",
                 "Combined.Install.destroyAB", "provideAB"]
    OLD["combined"].update({"ProjectedScope.reverse", "Combined.Native.abChecked", "Combined.Native.baChecked",
                 "Combined.Install.lifeAB", "Combined.Install.declareAB", "Combined.Install.stableAB"} |
                {"Combined." + n for n in "Started Declare total test first second held src dst main move inner".split()})


def root(job):
    return "InvokeCases." + CASES[job][0] + "."


def parts(job, worker):
    if worker.startswith("Install"):
        return ["installed", "verified", "safe", "outcome"]
    roles = ["caller", "selected"]
    if job == "combined":
        return roles + ["lookup", "linked", "witness"]
    roles += ["body", "linked", "lookup", "witness"]
    return roles if job in PROVIDERS else roles + ["verified", "safe", "outcome"]


def absent(names, forbidden, reason):
    clashes = {n for n in names if n in forbidden or any(n.startswith(f + ".") for f in forbidden)}
    check(not clashes, f"{reason} uses forbidden input {sorted(clashes)}")


def parse(out, label, mod, search):
    log = read(out / (label + ".json"))
    raw = out / (label + ".jsonl")
    src = out / (label + ".lean")
    check(log["exit"] == 0 and not (out / (label + ".stderr")).read_bytes() and
          log["output"] == digest(raw) and log["source"] == digest(src) and
          log["cwd"] == str(out) and log["compiler"] == digest(pinned_lean()) and
          log["LEAN_PATH"] == search and log["elapsedNs"] > 0, f"failed query {label}")
    if not mod:
        check(log["args"] == [str(pinned_lean()), "-j1", "-R", str(HERE), "-o",
              str(out / "RegistrationProbe.olean"), str(HERE / "RegistrationProbe.lean")] and
              not raw.read_bytes() and digest(src) == digest(HERE / "RegistrationProbe.lean"),
              "changed opaque control")
        return
    check(log["args"] == [str(pinned_lean()), "-j1", "--stdin"] and
          src.read_bytes() == module_command(mod), f"wrong module query {label}")
    deps, imports, attrs, keys, aliases = {}, {}, [], [], []
    for line in raw.read_text().splitlines():
        tag, *row = json.loads(line)
        if tag == "module":
            name, parents = row
            check(name not in imports, f"duplicate import {name}")
            imports[name] = parents
        elif tag == "decl":
            n, owner, kind, private, a, b, types, values = row
            check(n not in deps, f"duplicate declaration {n}")
            deps[n] = (owner, kind, a, b, private, sorted(types), sorted(values),
                       sorted(set(types) | set(values)))
        elif tag == "register":
            attrs.append(tuple(row))
        elif tag == "key":
            keys.append(row[0])
        elif tag == "alias":
            aliases.append(row)
        else:
            raise ValueError(f"unknown graph row {tag}")
    check(mod in imports and deps and attrs and len(set(attrs)) == len(attrs), f"missing imports in {label}")
    parents = {m: [d for d in ns if d in imports] for m, ns in imports.items()}
    check(close(parents, [mod], modules=True) == set(imports), f"detached import {mod}")
    check(all(d[0] in imports and set(d[-1]) <= deps.keys() for d in deps.values()), f"open graph {mod}")
    return deps, imports, attrs, keys, aliases


def visibility(job, worker, parents):
    local = {m for m in parents if m.startswith("tests.")}
    expected = JOBS[job][0] + JOBS[job][1][:JOBS[job][1].index(worker)+1]
    check(local == {PREFIX + w for w in expected}, f"unexpected worker imports {worker} {local}")
    install = worker.startswith("Install")
    if install and (job != "combined" or not scope_mode()):
        return
    expected_flat = INSTALL_AB if install else SCOPE_AB if scope_mode() else PUBLIC_AB
    flat = {m for m in parents if not m.startswith(("tests.", "Theseus."))}
    check(flat == ({"EraseInput"} if job == "erase" else expected_flat if job == "combined" else set()),
          f"provider in open imports {worker} {flat}")
    apps = {m.removeprefix("Theseus.Applications.") for m in parents if m.startswith("Theseus.Applications.")}
    permitted = {"unique": set("OwnerLedger OwnerMethod OwnerObserve OwnerUpdate OwnerDeclare "
                                "OwnerTransfer OwnerRegistration OwnerModel".split()),
                 "queue": {"QueuePublic"}}.get(job, set())
    check(apps == permitted, f"application barrier {worker} {apps}")


def registry(job, worker, graph, attrs, keys, blocked):
    grouped = defaultdict(list)
    for attr, key, name in attrs:
        grouped[attr, key].append(name)
    check(sorted(keys) == (["cpp_ledger", "cpp_operation", "cpp_resource"]
                           if job == "unique" else ["cpp_resource"]), f"unexpected label set {worker}")
    labels = {k: v for (t, k), v in grouped.items() if t == "label"}
    check(labels == ({"cpp_operation": OPERATIONS, "cpp_ledger": [OWNING + "provider"]}
                     if job == "unique" else {}), f"changed active labels {worker}")
    clients = [RADIX + "Buffer.Caller.rangeClient", RADIX + "scalarClient"]
    first = {"combined": "InvokeCases.Sequence.sequenceClient", "queue": RADIX + "Borrowed.client",
             "unique": RADIX + "Automatic.automaticClient"}
    if job in first:
        clients.insert(1 if scope_mode() and job == "combined" else 0, first[job])
    check(grouped["tactic", RADIX + "cppClient"] == clients, f"dispatch precedence {worker}")
    instances = grouped.get(("instance", ""), [])
    if job == "combined" and not scope_mode():
        check(all(n.endswith("._sizeOf_inst") for n in instances) and
              len(instances) == (14 if worker.startswith("Install") else 11), "unexpected package instance")
    elif job == "combined":
        reviewed = ("Combined.Native.Source DerivedPair.Shape Accumulator.Client.Check Accumulator.Client.Lifetime "
                    "Accumulator.Client.Names Accumulator.Client.Plan Accumulator.View Owner.Client.Plan "
                    "Owner.Client.Test Owner.Client.Empty Owner.View Owner.Names").split()
        if worker.startswith("Install"):
            reviewed = "DerivedPair.Shape.Input OwnerReset.Source.Selected Owner.Move.Ids Accumulator.Site".split() + reviewed
        check(instances == [n+"._sizeOf_inst" for n in reviewed], "unexpected package instance")
    else:
        check(instances == ([INSTANCE] if job == "queue" else []), "unexpected application instance")
    required = ["macro InvokeStore", "macro InvokePlan", "macro InvokeCell", "command Invoke",
                "tactic Invoke", "tactic InvokeStore"]
    if job == "combined":
        required += ["command InvokeClient", "tactic InvokeClient"] * 2
        required += ["macro Compose", "tactic Compose", "tactic Compose"]
    elif worker.startswith("Install"):
        required += ["command InvokeInstall", "tactic InvokeInstall"]
    hooks, report = [], []
    macros = AB_MACROS if scope_mode() and job == "combined" and worker.startswith("Install") else {}
    check(Counter((graph[n][0],n) for tag,_,n in attrs if tag == "macro" and graph[n][0] in AB_MACROS)
          == Counter(macros.items()), "installation macros")
    for tag, key, name in attrs:
        owner, _, a, b, *_ = graph[name]
        if owner.startswith((PREFIX, RADIX + "Invoke")):
            hooks.append(tag + " " + owner.split(".")[-1])
        if tag in ("macro", "command", "term", "tactic"):
            check(owner.startswith("Theseus.") or owner == PREFIX + "Compose" or
                  (tag == "macro" and macros.get(owner) == name),
                  f"unreviewed procedural registration {owner}")
        active = inspect_rule(graph, name, blocked | ({WITNESS} if tag in ("instance","label") else set()))
        absent(active, blocked, name)
        report.append(dict(role=tag, key=key, name=name, module=owner, lines=[a,b],
                           closure=len(active), private=sum(graph[n][4] for n in active)))
    check(Counter(hooks) == Counter(required), f"unreviewed invocation hooks {worker}")
    return report


def statements(job, directory):
    profile, _, fuel, _, _, _, _ = CASES[job]
    exports = {}
    controls = {}
    for arm in ARMS:
        local = directory / arm
        files = ["tests.framework.KernelDeps", "tests.framework.AuditModules", PREFIX + "Check"] + [
            PREFIX + w for w in JOBS[job][0] + JOBS[job][1] + ["Audit" + JOBS[job][1][0]]]
        for mod in files:
            path = mod.replace(".", "/") + ".lean"
            check((local / path).is_file() and (local / path.replace(".lean", ".olean")).is_file(),
                  f"absent input {path}")
            if arm == "invoke" or mod not in {PREFIX + w for w in JOBS[job][1]}:
                check(digest(local / path) == digest(ROOT / path), f"stale input {path}")
            check(read(local / (mod + ".json"))["exit"] == 0 and
                  not (local / (mod + ".stderr")).read_bytes(), f"failed input {mod}")
        replay = read(local / "replay.json")
        check(replay["cmd"] == "leanchecker" and replay["args"] == ["-v", *files] and
              replay["exit"] == 0 and not (local / "replay.stderr").read_bytes() and
              Counter((local / "replay.log").read_text().splitlines()) ==
              Counter("replaying " + m for m in files), f"wrong replay inventory {job}/{arm}")
        audit = (local / (files[-1] + ".log")).read_text().splitlines()
        check(Counter(audit) == Counter("matched " + root(job) + n for w in JOBS[job][1]
              for n in parts(job,w) if n != "selected"), f"missing endpoint checks {job}")
        controls[arm] = dict(replay=files, endpoints=audit)
    for w in JOBS[job][1]:
        source = (DIRECTORY / (w + ".lean")).read_text()
        text = strip_comments(source, ".lean")
        found = list(INVOCATION.finditer(text))
        check(len(found) == 1, f"unexpected command inventory {w}")
        m = found[0]
        installing = w.startswith("Install")
        check(m[1] == ("install" if installing else "invoke") and m[2] == profile and
              not (scan(m[0]).keys() & FORBIDDEN.keys()), f"unsafe command surface {w}")
        check(not hook_sites(w, text), f"unattributed hook inside {w}")
        authored = inventory(w, source)["patterns"]
        check(authored == ({"block number": [9]} if w == "Combined" else {}),
              f"unreviewed worker support {w}")
        site = text.count("\n", 0, m.start()) + 1
        rows = [json.loads(line) for line in (directory / "invoke" / (PREFIX+w+".log")).read_text().splitlines()]
        if installing:
            check(rows.pop() == PROVIDERS[job], f"provider sequence {w}")
        names = parts(job,w)
        target = dict(schema="theseus.invoke/1", root=root(job)[:-1], declarations=[root(job)+n for n in names],
                      install="required" if job in PROVIDERS and not installing else "closed")
        if not installing and job != "combined":
            target.update(fuel=fuel, proof="checked", replay="leanchecker -v")
        check(rows.pop() == target and len(rows) == len(names), f"wrong exports {w}")
        rendered = []
        for n, row in zip(names, rows, strict=True):
            term = row["source"]
            check(row == dict(schema="theseus.invoke-source/1",source=term) and
                  term.startswith(("def " if n == "selected" else "theorem ") + profile + "." + n + " "),
                  f"wrong expansion {w}/{n}")
            if n == "witness":
                check(f"Library.Execution.witness {fuel} " in term, f"witness budget {w}")
            check(not (scan(term).keys() & FORBIDDEN.keys()), f"hidden machine syntax {w}/{n}")
            rendered.append(term)
        start = source.index(m[0])
        expansion = (source[:start] + "open Theseus Theseus.Framework Theseus.Logic\n\n" +
                     "\n\n".join(rendered) + source[start+len(m[0]):])
        explicit = directory / "explicit" / DIRECTORY.relative_to(ROOT) / (w + ".lean")
        check(explicit.read_text() == expansion, f"explicit arm not derived from this invocation {w}")
        exports[w] = dict(command=m[0], line=site, names=names, declarationSource=rendered,
                          providers=PROVIDERS[job] if installing else [], manualPrefix=source[:start])
    return dict(workers=exports, checks=controls)


def obligations(job, part):
    # These are predecessor exclusions and independently named milestones,
    # in addition to the per-job Lean type equalities.
    program, header = CASES[job][-2:]
    r = root(job)
    need = set()
    reject = set(OLD[job])
    if part not in ("witness", "outcome"):
        reject.update([WITNESS, r+"witness"])
    if part in ("caller", "linked", "witness", "lookup", "verified", "safe", "outcome"):
        need.add(program)
    if part == "caller":
        reject.update([r+"body", r+"installed", r+"verified", "InvokeCases.circular",
                       "InvokeCases.pointerView", "Theseus.Library.Queue.concrete", OWNER+"representation",
                       "Owner.Provider", "Owner.Move", "Owner.Native", "Combined.Install", "Accumulator.concrete"])
        if job == "combined" and scope_mode():
            reject.update(["ProjectedScope.Outer", "ProjectedScope.provideAB", "DerivedPair.Shape.provision"])
        need.update({
            "queue": {INSTANCE},
            "unique": {OWNING+"provider", OWNING+"take"},
            "combined": ({"ProjectedScope.forward", "DerivedPair.Shape.requiresPair", "DerivedPair.Shape.Provision",
                          "DerivedPair.Shape.history", "DerivedPair.Shape.cursor", "InvokeCases.Region.retire"}
                         if scope_mode() else {"InvokeCases.entries"}) |
                        {"InvokeCases.Region.run", "InvokeCases.Region.close",
                         "InvokeCases.Sequence.interleave", "InvokeCases.Sequence.update",
                         "InvokeCases.Sequence.observe", "Accumulator.Spec.advance", "Accumulator.Spec.get"},
        }.get(job, set()))
    if part in ("body","linked"):
        need.update([header, "Theseus.Header.Linked"])
    if part == "body":
        reject.update([r+"caller",r+"installed",OWNER+"release"])
        if header != program:
            reject.add(program)
        need.update({"erase": {RADIX+"Invoke.suffix", RADIX+"Buffer.implement"},
                     "queue": {"InvokeCases.circular",RADIX+"Invoke.Store.check"},
                     "unique": {"InvokeCases.pointerView",RADIX+"Invoke.Cell.commit"}}.get(job,set()))
    if part == "selected":
        need.add(program if job == "combined" else header)
    if part == "lookup":
        need.add(r+"selected")
        if job != "combined":
            need.add(r+"linked")
    if part == "witness":
        need.add(WITNESS)
        reject.update([r+"verified", r+"caller", r+"installed", r+"body", "Theseus.Logic.VerifiedMain"])
    if part == "installed":
        if job == "combined":
            need.update([r+"caller", "Combined.Install.specAB", "Combined.Install.destroyAB",
                         "Accumulator.Client.Single.stepRun", "Accumulator.Client.Single.getRun",
                         "TransportSource.localB", "ShiftTest.mapB", "OwnerDestroy.Ready.teardown"])
            if scope_mode():
                need.update(["ProjectedScope.Outer.lifeAB", "ProjectedScope.Outer.stableAB",
                         "ProjectedScope.Outer.zeroAB", "ProjectedScope.Outer.lifetime", "ProjectedScope.Outer.retire",
                         "ProjectedScope.provideAB", "DerivedPair.Shape.provision", "DerivedPair.Shape.issue"])
        else:
            need.update([r+"linked", r+"body", *PROVIDERS[job]])
            if job == "unique":
                need.add(OWNER+"release")
    if part in ("verified", "safe", "outcome"):
        need.update([r+"caller", r+("installed" if job in PROVIDERS else "body")])
    if part == "safe":
        need.update([r+"verified", "Theseus.Logic.adequacy"])
    if part == "outcome":
        need.update([r+"verified", r+"witness", "Theseus.Logic.VerifiedMain.only"])
    return need, reject


def inventory(mod, source):
    text = strip_comments(source, ".lean")
    # The legacy machine-code diagnostic also matches the module path
    # tests.framework.invoke. Treat import statements as imports only.
    script = re.sub(r"^import [A-Za-z0-9_.]+$", "", text, flags=re.M)
    lines = text.splitlines()
    hooks = hook_sites(mod, text)
    generated = "-- Generated by theseus import" in source.splitlines()[:5]
    return dict(sha256=sha256(source.encode()).hexdigest(), generated=generated,
                patterns={} if generated else scan(script),
                hooks=[[i,lines[i-1].strip()] for i in hooks],
                tokens=[[m[0], text.count("\n",0,m.start())+1] for m in TOKEN.finditer(script)])


def summary(job, worker, arm, directory, data, profile, sources):
    graph, parents, attrs, keys, aliases = data
    visibility(job, worker, parents)
    prefix = root(job)
    roots = {prefix + n for w in JOBS[job][1] for n in parts(job,w)}
    checks = registry(job, worker, graph, attrs, keys, roots | OLD[job])
    registered = {n for _,_,n in attrs}
    for mod, n, resolved in aliases:
        check(n not in registered | roots and not mod.startswith(PREFIX),
              f"shadowed worker payload {n} in {mod} resolves in {resolved}")
    details = {}
    for mod in parents:
        if mod.startswith(PREFIX):
            src = directory / arm / (mod.replace(".", "/") + ".lean")
            key = arm + "/" + mod
        else:
            src = ROOT / DERIVED.get(mod,mod.replace(".", "/") + ".lean")
            key = mod
            if not src.exists():
                candidates = [ROOT / p / (mod + ".lean") for p in ("tests/framework",
                    "tests/framework/clients","tests/framework/edits","verification/deterministic/pair")]
                candidates = [c for c in candidates if c.is_file()]
                if not candidates:
                    continue
                check(len(candidates) == 1, f"ambiguous source for {mod}")
                src = candidates[0]
        if key not in sources:
            sources[key] = inventory(mod, src.read_text())
        if sources[key]["patterns"]:
            details[mod] = sources[key]["patterns"]
    current = PREFIX + worker
    hand = {"Erase": {"InvokeCases.clear"},
            "Combined": {"InvokeCases.contract", "InvokeCases.entries"}}.get(worker, set())
    attributed = {n for n, r in graph.items() if r[0] == current and r[2]}
    check(attributed == hand | {prefix+n for n in parts(job,worker)},
          f"unexpected handwritten or missing declaration in {worker}")
    stem = (directory / arm / (current.replace(".", "/") + ".lean")).read_text()
    check(set(re.findall(r"^import (\S+)$",stem,re.M)) ==
          set(parents[current]) - {"Init"}, f"wrong module text {worker}")
    ranges = {n: (*info[:4], info[-1]) for n,info in graph.items()}
    claims = {}
    for part in parts(job,worker):
        n = prefix + part
        owner, kind, a, b, private, types, values, _ = graph[n]
        check(owner == current and not private and
              kind == ("definition" if part == "selected" else "theorem"), f"wrong owner or role {n}")
        snippet = segment(stem, owner, a, b)
        if arm == "invoke":
            check(a == profile["line"] and snippet == profile["command"], f"misattributed invocation {n}")
        else:
            check(snippet == profile["declarationSource"][profile["names"].index(part)],
                  f"unmatched expansion {n}")
        need, reject = obligations(job,part)
        active = close(graph, [n])
        absent(active, reject, n)
        check(need <= active, f"missing dependencies for {n}: {sorted(need - active)}")
        check(not any(graph[i][1] == "axiom" for i in active), f"project axiom in {n}")
        claims[n] = dict(role=ROLES[part], lines=[a,b], type=types, value=values,
                         closure=len(active), registrations=sorted(active & registered),
                         required=sorted(need), rejected=sorted(reject), roles=sorted(active & roots),
                         support=support(ranges,details,active),
                         private=sorted(i for i in active if graph[i][4]),
                         opaque=sorted(i for i in active if graph[i][1]=="opaque"))
    workerNames = {n for n,r in graph.items() if r[0].startswith(PREFIX)}
    absent(workerNames, OLD[job], current)
    for n in workerNames:
        absent(close(graph,[n]), OLD[job], n)
    unresolved = [m for m in parents if not m.startswith(PREFIX) and m not in sources]
    check(set(unresolved) <= NATIVE, f"unreviewed source module {set(unresolved) - NATIVE}")
    return dict(claims=claims, imports=parents, workerPayload=sorted(workerNames),
                externalSourceModules=sorted(unresolved),
                registrationKeys=sorted(keys), registrations=checks,
                declarations=len(graph), duplicateOccurrences=aliases)


def compare(left, right):
    def canonical(data):
        graph, parents, attrs, keys, aliases = data
        terms = {n: [owner,kind,hidden,t,v] for n,(owner,kind,_,_,hidden,t,v,_) in graph.items()}
        return [terms,parents,attrs,keys,aliases]
    a, b = canonical(left), canonical(right)
    check(a == b, "changed type or value dependencies, ownership, imports or registration order")
    return sha256(json.dumps(a,separators=(",",":"),sort_keys=True).encode()).hexdigest()


def control(out, search):
    env = str(out) + os.pathsep + search
    parse(out, "fixture", None, env)
    graph, _, attrs, _, _ = parse(out, "control", "RegistrationProbe", env)
    bad, good = "RegistrationProbe.forwarded","RegistrationProbe.unrelated"
    for name in (bad, good):
        check(("label","cpp_operation",name) in attrs, f"missing control label {name}")
    hidden, = graph[bad][-2]
    target = "InvokeCases.Award.safe"
    check(graph[hidden][1] == "opaque" and graph[hidden][4] and target in graph[hidden][-2],
          "lost private opaque body")
    inspect_rule(graph, good, {target})
    try:
        inspect_rule(graph, bad, {target})
    except ValueError as err:
        check(str(err) == f"registration {bad} depends on forbidden proof ['{target}']", "wrong control rejection")
        return dict(accepted=good, rejected=bad, path=[bad,hidden,target], reason=str(err))
    raise ValueError("accepted injected private opaque registration")


def audit(out):
    paths = read(out / "jobs.json")
    check(set(paths) == set(JOBS), "unexpected job count")
    jobs = layout([paths[k] for k in JOBS])
    check(digest(DIRECTORY / "expected.json") == PROFILE, "changed statement profiles")
    profiles = read(DIRECTORY / "expected.json")
    check(profiles["schema"] == "theseus.invoke/1" and [c["name"] for c in profiles["cases"]] == list(JOBS)
          and profiles["arms"] == ["explicit-file","one-invocation"], "wrong case inventory")
    batch = {label:(mod,search) for label,mod,search in workers(jobs)}
    sources, cases = {}, {}
    for job, locked in zip(jobs,profiles["cases"],strict=True):
        directory = jobs[job]
        case = statements(job, directory)
        _, charge, fuel, answer, key, _, _ = CASES[job]
        check((locked["class"],locked["answer"],locked["key"]) == (charge,answer,key), f"changed case {job}")
        case.update(profile=locked, witnessBudget=fuel, arms={})
        check(read(directory / "checked.json") == dict(schema="theseus.invoke-checked/1",id=job,
              proof="checked",residuals=0,replay=[a+"/replay.json" for a in ARMS]), f"incomplete job {job}")
        for worker in JOBS[job][1]:
            pair = []
            for arm in ARMS:
                label = arm+"-"+worker
                data = parse(out,label,*batch[label])
                case["arms"][label] = summary(job,worker,arm,directory,data,case["workers"][worker],sources)
                pair.append(data)
            case["workers"][worker]["dependencyDigest"] = compare(*pair)
        cases[job] = case
    counts = {a:sum(len(r["claims"]) for c in cases.values() for n,r in c["arms"].items()
                    if n.startswith(a+"-")) for a in ARMS}
    check(counts == {"invoke":47,"explicit":47}, "required role inventory")
    return dict(schema="theseus.invoke-surface/1", cases=cases, roles=counts, sources=sources,
                opaqueControl=control(out,batch["invoke-Award"][1]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--scope", action="store_true")
    args = parser.parse_args()
    if args.scope:
        activate()
    result = audit(args.out.resolve(strict=True))
    if args.report:
        write(args.report,result)
    print("Audited five invocation pairs, 47 roles per arm, 16 import graphs and the opaque control")
