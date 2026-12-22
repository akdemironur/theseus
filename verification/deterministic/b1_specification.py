"""Plan and inspect the eight ordered specification arms. A supervisor supplies execution."""
from importlib.util import module_from_spec, spec_from_file_location
import os
from pathlib import Path
import re
import sys
import time

BASE = "verification/deterministic/"
SELF = BASE + "b1_specification.py"
READER = BASE + "spec-audit/check.py"
SCHEMA = "theseus.b1-specification/2"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as cov
from b1_coverage import encode, key, need
from development import workflow as w
from development.workflow import digest, same
spec = spec_from_file_location("specification_audit", w.ROOT / READER)
panel = module_from_spec(spec)
spec.loader.exec_module(panel)

# Positions in the independently reviewed status.expected. UniqueWitness emits
# BOTH queries. Never count the extra physical reports as a second result.
PARTS = {
    ("debit", "original"): ("original", list(range(10)), "exactly"),
    ("debit", "mutate-contract"): ("contract", [10], "cheaper"),
    ("debit", "mutate-body"): ("body", [11], "exactly"),
    ("debit", "equivalent"): ("equivalent", [12, 13], "exactly"),
    ("unique", "original"): ("ownership", [14, 15], "transfer"),
    ("unique", "mutate-contract"): ("ownership", [16], "retained"),
    ("unique", "mutate-body"): ("drop", [17], "transfer"),
    ("unique", "equivalent"): ("take", [18], "transfer"),
}
# The original 17 statuses and 32-file digest are unchanged. These two
# reviewed commands each contribute one more query, against the same transfer.
CHANGES = {
    "drop": dict(prog="DropProgram", ns="TransferCheck.Dropped", module="UniqueBodyEdit",
                 sha="d6c627503ff3d523dba96dd5b4ff283a2741a363ce48da2aecbe3d4a31dcaf5a",
                 loc="7:10", status="contractCounterexample", query="Test.counterexample start leak",
                 roots="failsDisposal refutation replies terminates complete outcome"),
    "take": dict(prog="TakeProgram", ns="TransferCheck.Readopted", module="UniqueEquivalent",
                 sha="780fa8b503ecc32eb73e7e9c62ca956ea2e48dafe5e562e4b4a12a4a840700fe",
                 loc="7:15", status="equivalentObservations", query="Test.equivalent observations",
                 roots="sameDisposal unchanged correct replies terminates complete outcome"),
}
OWNED = ["OwnedCover", "OwnedProgram", "OwnedCorrect", "OwnedTotal"]
COMMON = ["UniqueContract", *OWNED, "UniqueBehavior"]
EXTRA = ["drop.cpp", "take.cpp", "UniqueBodyEdit.lean", "UniqueEquivalent.lean",
         "UniqueBehavior.lean", *("owned/" + m + ".lean" for m in OWNED)]
PINS = "f641662efaa9446881cedd8c0929c1d4039932e8cd9a077d8dd3b4430b991e84"

ORDER = [(case, arm) for case in ("debit", "unique")
         for arm in ("original", "mutate-contract", "mutate-body", "equivalent")]
WRONG = "proof:wrong-observation"
REPORTS = ["report:unknown-as-proof", "report:survival-as-defect", "report:permission-as-reachability"]
CLI = ".lake/build/bin/theseus"


def line(rows):
    return b"".join(encode(r) + b"\n" for r in rows)


def public_slots():
    _, matrix, _ = cov.policies()
    row, = [r for r in matrix["rows"] if r["id"] == "specification"]
    slots = list(cov.slots(dict(matrix, rows=[row]), []))
    same([(s["case"], s["arm"]) for s in slots], ORDER, "specification order")
    for s in slots:
        same([s["trial"], s["lane"], s["input"], s["cohort"], s["condition"]],
             [1, "independent", "specification-only", "public", None], "public slot")
        same(s["controls"], REPORTS + ([WRONG] if s["case"] == "debit" else []), "controls")
        same(s["replay"], ["consistency", "reachability", "counterexample"], "replay")
    return slots


def reviewed(src):
    """Load the pinned public commands. Neither status.expected nor the CLI log alone is an oracle."""
    need(Path.cwd() == panel.ROOT == w.ROOT and Path(__file__).resolve() == w.ROOT / SELF
         and Path(panel.__file__).resolve() == w.ROOT / READER, "wrong local reader")
    files = panel.sources()
    extra = {panel.SUITE + "/" + path: panel.read(w.ROOT / panel.SUITE / path) for path in EXTRA}
    same(panel.digest(extra), PINS, "additional ownership sources")
    files.update(extra)
    for p in [*files, SELF, READER, str(w.SELF), str(w.AUDIT / "check.py"),
              BASE + "b1_coverage.py", BASE + "b1_order.py"]:
        same(digest(w.ROOT / p), src["files"][p]["sha256"], "reviewed source " + p)
    return files


def queries(files, role):
    kind, modules, roots = panel.ARMS[role]
    if kind:
        cpp = f"{panel.SUITE}/{kind}.cpp"
        ns, symbol, site = "Debit", "_Z5debitRi", cpp + ":2:7"
        inputs, native = [cpp], panel.NATIVE[kind]
    else:
        cpp = panel.CPP
        ns, symbol, site = "TransferCheck", "main", cpp + ":5:13"
        inputs, native = [cpp, panel.HEADER], cov.digest(files[panel.UNIQUE])
        for path in inputs:
            need(f"-- {path} SHA256 {cov.digest(files[path])}".encode() in files[panel.UNIQUE],
                 "UniqueInt input")
        need(f'atLoc := "{site}"'.encode() in files[panel.UNIQUE], "ownership site")
    names = modules.split()
    claims = [ns + "." + r for r in roots.split()]
    if role == "original":
        claims += ["Debit.noWrongObservation", "Debit.noPromotion", "Debit.disjoint"]
    traces = {}
    for m in names:
        trace = panel.queries(files[f"{panel.SUITE}/{m}.lean"], ns, symbol, site)
        traces[m] = list(trace)
        need(all(not r["checked"] or r["theorem"] in claims for r in traces[m]), "uncovered query")
    replay = names.copy()
    if role == "original":
        replay.insert(1, replay.pop(3))
    if kind:
        replay = (panel.ENGINE if role == "original" else []) + ["DebitContract", "DebitProgram", *replay]
    return dict(role=role, kind=kind, cpp=cpp, code=[cov.digest(files[p]) for p in inputs],
                native=native, site=site, claims=claims, traces=traces, replay=replay)


def supplement(files, role, permission):
    change = CHANGES[role]
    ns, proof, native = change["ns"], change["module"], change["prog"]
    cpp = f"{panel.SUITE}/{role}.cpp"
    site = cpp + ":" + change["loc"]
    claims = [ns + "." + r for r in change["roots"].split()]
    expected = dict(checked=True, contract="transfer", key="main", query=change["query"],
                    site=site, source="source", status=change["status"], theorem=claims[0])
    traces, prints = {}, {}
    for mod in [*COMMON, proof]:
        rel = ("owned/" if mod in OWNED else "") + mod + ".lean"
        raw = files[panel.SUITE + "/" + rel]
        if mod == "UniqueContract":
            # Its permission query is re-emitted, with the original site.
            traces[mod] = permission
        else:
            traces[mod] = list(panel.queries(raw, ns, "main", site))
            same(traces[mod], [expected] if mod == proof else [], "selected ownership query " + mod)
        if mod in OWNED:
            namespace, = re.findall(r"^namespace ([.\w]+)$", raw.decode(), re.M)
            names = re.findall(r"^#print axioms ([.\w]+)$", raw.decode(), re.M)
            prints[mod] = [namespace + "." + n for n in names]
    same([len(prints[m]) for m in OWNED], [3,2,8,3], "owned report coverage")
    claims += ["TransferCheck." + n for n in ("missesLeak", "observedReply", "originalReply",
                                              "Cover.Tree.realized", "correct", "allHistories")]
    return dict(role=role, kind=role, cpp=cpp, code=[cov.digest(files[cpp]), cov.digest(files[panel.HEADER])],
                native=change["sha"], site=site, claims=claims, traces=traces, prints=prints,
                replay=[*COMMON, native, proof])


def opposite(entries):
    """Compare source content, translation, contract declaration and selected symbol."""
    for case in ("debit", "unique"):
        base = entries[(case, "original")]
        for arm in ("mutate-contract", "mutate-body", "equivalent"):
            item = entries[(case, arm)]
            keep_code = arm == "mutate-contract"
            if case == "unique":
                same(item["code"][1:], base["code"][1:], "fixed UniqueInt header")
            same([item["code"] == base["code"], item["native"] == base["native"],
                  item["contract"] == base["contract"]], [keep_code, keep_code, not keep_code],
                 "fixed side " + case + "/" + arm)
            same(item["contract"][0], base["contract"][0], "shared contract definitions")


def inventory(src):
    files = reviewed(src)
    groups = {r: queries(files, r) for r in panel.ARMS}
    table = [q for g in groups.values() for rows in g["traces"].values() for q in rows]
    need(line(table) == files[panel.SUITE + "/status.expected"], "public status table")
    for role, change in CHANGES.items():
        groups[role] = supplement(files, role, groups["ownership"]["traces"]["UniqueContract"])
        table += groups[role]["traces"][change["module"]]
    entries, selected = {}, []
    for k, slot in zip(ORDER, public_slots(), strict=True):
        role, indices, contract = PARTS[k]
        part = groups[role]
        rows = [table[i] for i in indices]
        available = [q for trace in part["traces"].values() for q in trace]
        need(all(q in available for q in rows), "wrong physical arm")
        need(any(q["contract"] == contract and (q["checked"] or
                 (k[1] == "equivalent" and q["status"] == "unknownEquivalence")) for q in rows),
             "missing selected contract")
        selected.extend(indices)
        module = "DebitContract" if k[0] == "debit" else "UniqueContract"
        pin = cov.digest(files[f"{panel.SUITE}/{module}.lean"])
        entries[k] = dict(part, slot=slot, selected=rows, contract=[pin, contract])
    same(selected, list(range(len(table))), "ordered, disjoint attribution")
    opposite(entries)
    return list(entries.values())


def complete(entries):
    same([(e["slot"]["case"], e["slot"]["arm"]) for e in entries], ORDER, "eight ordered slots")
    same(len(entries), 8, "complete row")


def payload(entry):
    names = entry["replay"]
    targets = ["`" + n for n in names if not n.endswith("Audit")]
    claims = ["``" + n for n in entry["claims"]]
    text = "".join("import " + n + "\n" for n in ["tests.framework.AuditParts", *names])
    text += ("open Lean Theseus.Tests\nset_option maxHeartbeats 10000000 in\n"
             "run_cmd Lean.Elab.Command.liftCoreM do\n  checkParts (← getEnv) ["
             + ",".join(targets) + "] [] [" + ",".join(claims) + "]\n")
    return text.encode()


def steps(folder, entry):
    """Commands a supervisor must execute and observe, each with separate raw streams."""
    change = CHANGES.get(entry["role"])
    common, work = folder / "common", folder / "work"
    roots = w.c.search_roots(w.c.default_prefix())
    for m in [*entry["replay"], "Payload", "UniqueWitness", "UniqueChangesAudit",
              "DropProgram", "TakeProgram", "UniqueBodyEdit", "UniqueEquivalent", "tests.framework.KernelDeps",
              "tests.framework.AuditModules", "tests.framework.AuditParts"]:
        if m not in panel.ENGINE:
            need(not any(os.path.lexists(r / (m.replace(".", "/") + ".olean")) for r in roots),
                 "shadowed local module " + m)

    def job(name, argv, obj=None, shared=False):
        local = [common] if shared else [work, common]
        env = dict(w.environment(), TMPDIR=str(folder),
                   LEAN_PATH=os.pathsep.join(map(str, [*local, *roots])))
        return dict(name=name, cwd=str(w.ROOT), argv=list(map(str, argv)), env=env,
                    artifact=str(obj.relative_to(folder)) if obj else None)

    def compile_module(m, src, shared=False):
        path = m.replace(".", "/")
        dst = (common if shared else work) / (path + ".olean")
        flags = ["-DElab.async=false"] if change else []
        return job(m, ["lean", "-j1", *flags, "-R", src, "-o", dst, Path(src) / (path + ".lean")], dst, shared)

    yield compile_module("tests.framework.KernelDeps", ".", True)
    if not entry["kind"] or change:
        yield job("base-read", [CLI, "import", panel.CPP, panel.UNIQUE,
                                "--name", "Theseus.Library.Unique.programA", "--link", panel.HEADER])
    if change:
        # Independent common derivation before this arm's translation is present.
        for m in COMMON:
            yield compile_module(m, panel.SUITE + ("/owned" if m in OWNED else ""))
    if entry["kind"]:
        if not change:
            yield compile_module("DebitContract", panel.SUITE, True)
        module = change["prog"] if change else "DebitProgram"
        decl = change["ns"] + ".program" if change else "Debit.program"
        native = work / (module + ".lean")
        args = [CLI, "import", entry["cpp"], native, "--name", decl]
        if change:
            args += ["--link", panel.HEADER, "--include", "examples/library"]
        yield job("write", [*args, "--write"], native)
        yield job("read", args, native)
        yield compile_module(module, work)
    for m in ([change["module"]] if change else entry["traces"]):
        yield compile_module(m, panel.SUITE)
    for m in ("tests.framework.AuditModules", "tests.framework.AuditParts"):
        yield compile_module(m, ".", True)
    yield compile_module("Payload", work)
    yield job("replay", ["leanchecker", "-v", *entry["replay"], "Payload"])


def bind(root, src, entry, fresh=False):
    """One independent job per arm. Its anchor is the last named kernel command."""
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(w.ROOT)
         and not set(":\n\r\\").intersection(str(root)), "external root")
    slot = entry["slot"]
    out = "spec-" + slot["case"] + "-" + slot["arm"] + "-" + slot["slot"]
    folder = root / out
    need(not fresh or not os.path.lexists(folder), "reused specification output")
    last = list(steps(folder, entry))[-1]
    policy = dict(policy=key(slot), lane=slot["lane"], revision=src["commit"])
    return dict(keys=["slot/" + slot["slot"]], output=out, revision=src["commit"],
                policy=key([policy]), lane=slot["lane"], condition=None, argv=last["argv"], env=last["env"])


def jobs(root, src, fresh=False):
    entries = inventory(src)
    adjudicate(entries)
    return [bind(root, src, e, fresh) for e in entries]


def approved(release, snapshot, plan, review, pin, root):
    """Reject a syntactically reviewed command that differs from a local recipe."""
    routes = dict(cov.check(release, snapshot, plan, review, pin)["final"])
    lock = cov.read(review, pin)
    src = cov.read(snapshot, lock["snapshot"])["source"]
    commands = jobs(root, src)
    last = 0
    for command in commands:
        key_name, = command["keys"]
        route = routes[key_name]
        same([route["command"], route["output"], route["ordinal"]],
             [key(command), command["output"], 0], "reviewed specification command")
        need(last < route["wave"], "specification barrier")
        last = route["wave"]
    return src, commands


def produce(root, src, commands, review_pin, index, preceding, invoke, clock=time.monotonic_ns):
    """Supervise one approved slot. invoke(step, stdout, stderr) returns the integer exit status.

    The caller authenticates approved() and the preceding stamp, supplies a monitored runner
    and seals the returned stamp. Commands passed to invoke are always rebuilt locally.
    """
    need(type(index) is int and 0 <= index < len(ORDER), "specification index")
    need(re.fullmatch("[0-9a-f]{64}", review_pin), "review digest")
    entries = inventory(src)
    adjudicate(entries)
    same(commands, [bind(root, src, e) for e in entries], "approved specification series")
    entry = entries[index]
    job = bind(root, src, entry, True)
    start = clock()
    previous = None
    if index:
        prior = commands[index-1]
        path = root / prior["output"] / "receipt.json"
        previous = digest(path)
        data = cov.read(path, previous)
        same(preceding, dict(command=key(prior), sha256=previous, startNs=data["startNs"],
                             endNs=data["endNs"], exit=0), "preceding specification stamp")
        same([data["command"], data["review"], data["exit"]], [key(prior), review_pin, 0],
             "preceding specification job")
        need(data["endNs"] <= start, "preceding specification interval")
    else:
        need(preceding is None, "unexpected predecessor")
    folder = root / job["output"]
    folder.mkdir(mode=0o700)
    (folder / "common/tests/framework").mkdir(parents=True)
    (folder / "work").mkdir()
    rows = []
    for step in steps(folder, entry):
        name = step["name"]
        artifact = folder / step["artifact"] if step["artifact"] else None
        if artifact:
            need(os.path.lexists(artifact) == (name == "read"), "preexisting output " + name)
        if name == "Payload":
            with (folder / "work/Payload.lean").open("xb") as f:
                f.write(payload(entry))
        log = folder / "logs" / name
        log.mkdir(parents=True)
        out, err = log / "stdout", log / "stderr"
        lo = clock()
        try:
            with out.open("xb") as stdout, err.open("xb") as stderr:
                status = invoke(step, stdout, stderr)
        except Exception as exc:
            w.write(folder / "failed.json", dict(review=review_pin, command=key(job), steps=rows,
                    pending=step, startNs=lo, endNs=clock(), error=type(exc).__name__))
            raise
        hi = clock()
        row = dict(step, startNs=lo, endNs=hi, exit=status, stdout=digest(out), stderr=digest(err),
                   sha256=digest(artifact) if artifact and artifact.is_file() else None)
        rows.append(row)
        if type(status) is not int or status or err.stat().st_size or (artifact and not row["sha256"]):
            w.write(folder / "failed.json", dict(review=review_pin, command=key(job), steps=rows))
            raise ValueError("failed specification child " + name)
        if name in ("base-read", "read", "write"):
            try:
                translation(entry, name, folder, step["artifact"], out.read_bytes(), row["sha256"])
            except (ValueError, OSError):
                w.write(folder / "failed.json", dict(review=review_pin, command=key(job), steps=rows,
                                                      error="invalid translation"))
                raise
    with (folder / "status.jsonl").open("xb") as f:
        for m in entry["traces"]:
            if m not in entry.get("prints", {}):
                f.write((folder / "logs" / m / "stdout").read_bytes())
    end = clock()
    receipt = record(folder, entry, job, review_pin, previous, start, end, rows)
    path = folder / "receipt.json"
    w.write(path, receipt)
    stamp = dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(path))
    one(root, src, entry, job, review_pin, previous, stamp)
    return stamp


def semantic(row):
    """A checked query, a permission and a synthetic notice have different force."""
    cov.fields(row, "checked contract key query site source status theorem")
    if row["query"] == "diagnostic":
        need(row["checked"] is False and row["theorem"] is None and row["status"] in panel.NOTICES,
             "notice used as evidence")
    else:
        head = row["query"].split()[0]
        need(head.startswith("Test.") and head[5:] in panel.STATUS and row["checked"] is True and
             isinstance(row["theorem"], str) and row["theorem"] and
             row["status"] == panel.STATUS[head[5:]], "wrong query classification")


def controls(rows):
    """Three in-memory negative controls on the exact accepted queries."""
    for q in rows:
        semantic(q)
    table = {q["status"]: q for q in rows}
    for status, change in [("unknownEquivalence", dict(checked=True, theorem="FalseClaim")),
                           ("survivedInput", dict(status="contractCounterexample")),
                           ("permissionOnly", dict(status="executionWitness"))]:
        try:
            semantic(dict(table[status], **change))
        except ValueError:
            continue
        raise ValueError("accepted invalid promotion " + status)
    return REPORTS


def assumptions(stdout, names):
    """Read only the named support declarations in source order, outside query JSON."""
    result = {}
    for name, raw in zip(names, stdout.decode("utf8").splitlines(keepends=True), strict=True):
        if name == "TransferCheck.legalStart":
            same(raw, f"'{name}' does not depend on any axioms\n", "legal start assumption report")
            result[name] = []
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([.A-Za-z, ]+)\]\n", raw)
        need(match and match[1] == name, "wrong assumption report " + name)
        used = match[2].split(", ")
        need(len(used) == len(set(used)) and set(used) <= {"propext", "Classical.choice", "Quot.sound"},
             "invalid assumptions " + name)
        result[name] = used
    return result


def translation(entry, name, folder, artifact, output, pin):
    if name == "base-read":
        cpp, decl, dest = panel.CPP, "Theseus.Library.Unique.programA", panel.UNIQUE
    else:
        change = CHANGES.get(entry["role"])
        cpp, dest = entry["cpp"], folder / artifact
        decl = change["ns"] + ".program" if change else "Debit.program"
        same(pin, entry["native"], "fixed native translation")
        native = panel.read(dest)
        if change:
            for path, h in zip([cpp, panel.HEADER], entry["code"], strict=True):
                need(f"-- {path} SHA256 {h}\n".encode() in native, "linked program input " + path)
            need(f"def {decl} : Theseus.Program :=\n".encode() in native, "linked program declaration")
        else:
            need(f"-- Source SHA256 {entry['code'][0]}".encode() in native, "debit source binding")
        need(f'atLoc := "{entry["site"]}"'.encode() in native, "selected site")
    need(output == f"Checked {cpp} as {decl} in {dest}\n".encode(), "native log")


def record(folder, entry, job, review, prior, lo, hi, records):
    """Reconstruct a single success from authenticated observations and retained bytes."""
    need(type(lo) is type(hi) is int and 0 < lo < hi, "specification interval")
    need(re.fullmatch("[0-9a-f]{64}", review), "review digest")
    names = {"work/Payload.lean", "status.jsonl"}
    logs, axioms = {}, {}
    prev = lo
    for step, row in zip(steps(folder, entry), records, strict=True):
        n, artifact = step["name"], step["artifact"]
        a, b = row["startNs"], row["endNs"]
        need(type(a) is type(b) is int and prev <= a < b <= hi, "step order " + n)
        prev = b
        out, err = ["logs/" + n + "/" + f for f in ("stdout", "stderr")]
        names.update((out, err))
        need(not panel.read(folder / err), "diagnostics " + n)
        logs[n] = panel.read(folder / out)
        if artifact:
            names.add(artifact)
            w.c.regular(folder / artifact)
            if artifact.endswith(".olean"):
                with (folder / artifact).open("rb") as f:
                    head = f.read(14)
                need(head == b"olean\x04\x014.37.1\0", "bad Lean object " + n)
        same(row, dict(step, startNs=a, endNs=b, exit=0, stdout=digest(folder / out),
                       stderr=digest(folder / err), sha256=digest(folder / artifact) if artifact else None),
             "child " + n)
        if n in ("base-read", "read", "write"):
            translation(entry, n, folder, artifact, logs[n], row["sha256"])
        elif n in entry.get("prints", {}):
            axioms[n] = assumptions(logs[n], entry["prints"][n])
        elif n not in ("replay", "Payload"):
            need(logs[n] == line(entry["traces"].get(n, [])), "query log " + n)
    raw = panel.read(folder / "work/Payload.lean")
    need(raw == payload(entry), "payload source")
    replay = ["replaying " + m + "\n" for m in [*entry["replay"], "Payload"]]
    role, modules = entry["role"], list(entry["traces"])
    if role in CHANGES:
        role, modules = "ownership", entry["replay"]
    acks = panel.audit({"Payload.lean": raw, "actual": logs["replay"], "coverage.log": logs["Payload"],
                        "expected": "".join(sorted(replay)).encode()},
                       role, modules, entry["claims"])
    status = panel.read(folder / "status.jsonl")
    need(status == b"".join(logs[m] for m in entry["traces"] if m not in axioms), "aggregate query order")
    return dict(schema=SCHEMA, command=key(job), review=review, previous=prior,
                specification=key(entry), startNs=lo, endNs=hi, exit=0, steps=records,
                reports=entry["selected"], acknowledgements=acks, assumptions=axioms,
                files={p: digest(folder / p) for p in sorted(names)})


def one(root, src, entry, job, review, prior, before):
    same(job, bind(root, src, entry), "specification job")
    need(re.fullmatch("[0-9a-f]{64}", before["sha256"]), "receipt digest")
    folder = root / job["output"]
    pin = before["sha256"]
    receipt = cov.read(folder / "receipt.json", pin)
    lo, hi = before["startNs"], before["endNs"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=pin), "supervisor")
    observed = record(folder, entry, job, review, prior, lo, hi, receipt["steps"])
    same(receipt, observed, "specification receipt")
    names = ["receipt.json", *observed["files"]]
    w.c.exact(folder, names)
    need(all((folder / p).stat().st_nlink == 1 for p in names), "aliased arm data")
    same(digest(folder / "receipt.json"), pin, "receipt during inspection")
    return dict(key=job["keys"][0], receipt=pin, reports=observed["reports"],
                assumptions=observed["assumptions"],
                acknowledgements=observed["acknowledgements"], elapsedNs=hi-lo)


def adjudicate(entries):
    """Require independent sources plus the intended, contract-bound distinguishing inputs."""
    complete(entries)
    opposite(dict(zip(ORDER, entries, strict=True)))
    rows = [q for e in entries for q in e["selected"]]
    checks = controls(rows)
    claims = [q["theorem"] for q in rows if q["checked"]]
    need(len(claims) == len(set(claims)), "duplicated proof credit")
    need("Debit.noWrongObservation" in entries[0]["claims"], "missing wrong observation proof")
    for e in entries:
        case, arm = e["slot"]["case"], e["slot"]["arm"]
        ask = [(r["status"], r["query"]) for r in e["selected"] if r["contract"] == e["contract"][1]]
        if arm == "original":
            need(any(s == "executionWitness" for s, _ in ask), "missing positive witness")
        elif arm == "equivalent":
            need(any(s in ("equivalentObservations", "unknownEquivalence") for s, _ in ask),
                 "unresolved or equivalent control required")
        else:
            need(any(s == "contractCounterexample" for s, _ in ask), "missing distinguishing input")
        if case == "debit" and arm == "original":
            need({"inconsistencyProved", "excludedInput", "permissionOnly", "unreachableWithSibling"} <=
                 {r["status"] for r in e["selected"]}, "four debit controls")
    return dict(checked=len(claims), notices=len(rows)-len(claims),
                reportControls=checks, proofControl="Debit.noWrongObservation")


def check(root, src, jobs, review_pin, before):
    """Caller first authenticates the eight ordered routes, review, snapshot and supervisor rows."""
    entries = inventory(src)
    summary = adjudicate(entries)
    prior, end, answers = None, 0, []
    for e, job, stamp in zip(entries, jobs, before, strict=True):
        result = one(root, src, e, job, review_pin, prior, stamp)
        need(end <= stamp["startNs"], "overlapping or reordered specification trials")
        prior, end = stamp["sha256"], stamp["endNs"]
        answers.append(result)
    for job, answer in zip(jobs, answers, strict=True):
        same(digest(root / job["output"] / "receipt.json"), answer["receipt"], "changed earlier receipt")
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                revision=src["commit"], review=review_pin, arms=answers, **summary)
