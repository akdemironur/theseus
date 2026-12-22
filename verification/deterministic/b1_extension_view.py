"""Read B1 extension outputs. No loading, evaluation or execution of a campaign or its readers.

The assertion sets are transcribed from the fixed public release in b1_publicroots.RECIPES,
scripts/axiom_report.py, scripts/framework_vc_inventory.py and fuzz/disposal.py. The B1
adapter binds selectors after release and checks the exact stage inventory and schedule.
"""
from collections import Counter
import json
import os
from pathlib import Path
import re

from b1_current_build import same, digest
from b1_coverage import need as require

PY = ["python3", "-B"]


def parse(text):
    def unique(pairs):
        out = dict(pairs)
        require(len(pairs) == len(out), "duplicate JSON fields")
        return out
    out = json.loads(text, object_pairs_hook=unique)
    json.dumps(out, allow_nan=False)
    return out


def obj(path):
    require(path.resolve(strict=True) == path and path.is_file(), "indirect extension evidence")
    return parse(path.read_text())


ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})


def check_axioms(source, output, namespace):
    """Require one matching declaration name for every #print axioms target."""
    expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
    found = set()
    lines = iter(output.splitlines())
    for line in lines:
        match = re.fullmatch(r"'(\S+)' (depends on axioms: .*|does not depend on any axioms)", line.strip())
        if not match:
            continue
        name, report = match.groups()
        if not name.startswith(namespace + "."):
            raise ValueError(f"unexpected audited declaration {name}")
        require(name[len(namespace) + 1:] not in found, "duplicate axiom report")
        found.add(name[len(namespace) + 1:])
        if report.startswith("depends"):
            while not report.endswith("]"):
                part = next(lines, None)
                if part is None or not part.startswith(" "):
                    raise ValueError(f"incomplete axiom list for {name}")
                report += " " + part.strip()
            packed = re.fullmatch(r"depends on axioms: \[([^\[\]]+)\]", report)
            if not packed:
                raise ValueError(f"malformed axiom list for {name}")
            unexpected = {word.strip() for word in packed[1].split(",")} - ALLOWED
            if unexpected:
                raise ValueError(f"unexpected axiom in {name}: {unexpected}")
    if found != expected:
        raise ValueError(f"missing or unexpected audit entries: {found ^ expected}")
    return len(found)


LOOP = "body.range.p0.loop"
NEXT = LOOP + ".body.succ.range.p0.range.rest.range.rest.range.p0.range.p0.next"
EFFECT = "store.after.effects"
# (suffix, class, initially solved) for each application in the checked scripts.
EXPECTED = (
    ("Clearing", LOOP, "loop", [
        ("initiation", "initiation", True), ("locals", "footprint", True),
        ("cost", "cost", True), ("footprint", "footprint", False),
        ("guard", "guard", False), ("body", "body", False), ("exit", "exit", False)]),
    ("Clearing", NEXT, "advance", [
        ("preservation", "preservation", True), ("progress", "progress", True),
        ("locals", "footprint", True), ("cost", "cost", True), ("footprint", "footprint", False)]),
    ("SlotUpdate", EFFECT, "Effects.finish", [
        ("restore", "footprint", True), ("transition", "transition", True),
        ("normal", "normal", True), ("footprint", "footprint", False),
        ("events", "events", True), ("budget", "cost", True), ("cost", "cost", False)]),
)


def totals(logs):
    expected = {(module, f"{prefix}.{suffix}"): (kind, solved, "Theseus.Framework.VC."+rule)
                for module, prefix, rule, rows in EXPECTED for suffix, kind, solved in rows}
    actual = {}
    attempts, closed = Counter(), Counter()
    if logs.keys() != {"Clearing", "SlotUpdate", "Releasing"}:
        raise ValueError("wrong obligation modules")
    for module, text in logs.items():
        for line in text.splitlines():
            if not line.startswith('{"'):
                continue
            row = parse(line)
            if "attempt" not in row:
                continue
            key = module, row["attempt"]
            if key in actual:
                raise ValueError(f"duplicate obligation {key}")
            if type(row.get("closed")) is not bool or set(row) != {"attempt", "class", "closed", "rule"}:
                raise ValueError(f"invalid solver event {key}")
            actual[key] = row["class"], row["closed"], row["rule"]
            if expected.get(key) != actual[key]:
                raise ValueError(f"changed obligation {key} {actual[key]}")
            attempts[row["class"]] += 1
            closed[row["class"]] += int(row["closed"])
    if actual != expected or len(actual) != 19:
        raise ValueError(f"missing obligations {sorted(expected.keys() - actual.keys())}")
    return {k: [closed[k], n] for k, n in sorted(attempts.items())}


EXTENSION_TOTALS = {
    "sources": [12, 40, 40, 8], "orders": [2, 8, 12, 2], "ownership": [8, 32, 48, 22],
    "conditions": [12, 48, 61, 24], "exceptions": [14, 56, 58, 0],
    "collections": [10, 40, 66, 0], "owners": [24, 96, 140, 16],
    "contracts": [14, 56, 84, 26], "growth": [4, 8, 4, 2], "workers": [2, 8, 16, 2],
}
STREAMS = {
    "source_views": "order scopes call style n",
    "effect_clients": "form calls order initial style",
    "argument_orders": "operands expression observation style n",
    "scoped_clients": "",
}
CLIENTS = {"range_clients", "borrowed_clients", "circular_clients"}
SCRIPTS = {"automatic_guard", "automatic_owner", "integral_casts", "member_unwind"}


def variant_plan(entry, i, variant):
    driver = entry["script"][0]
    modules, reject, reports = list(entry["modules"]), list(entry["reject"]), entry["reports"]
    path, status = f"{i:03d}-{variant}/result.json", "complete"
    if driver in {"source_views", "effect_clients", "argument_orders", "borrowed", "scoped_clients"}:
        path = f"case-{i}/manifest.json"
    if driver == "source_views":
        path = f"case-{i}/{variant}/manifest.json"
        (modules if variant == "original" else reject).append("Body")
        reports = {"original": 5, "callee": 3, "update": 4}[variant]
    elif driver in ("borrowed_clients", "circular_clients", "renewals"):
        path, status = f"{i:03d}/result.json", "pass"
    elif driver in ("range_proofs", "range_clients"):
        status = "pass"
        if driver == "range_clients":
            # The client driver enumerates the flattened list of (point, kind)
            # tasks. The body driver numbers points before expanding the kinds.
            path = f"{2*i + ('paint', 'reverse').index(variant):03d}-{variant}/result.json"
        if driver == "range_proofs" and i == 0 and variant == "paint":
            modules.append("Refute")
            reject += ["OneBranch", "Short", "Weak"]
            reports += 1
    elif driver == "condition_proofs":
        path, status = f"{i:04d}/record.json", "Check"
        if i == 0:
            reject += ["Cleanup", "Exceptional", "Missing"]
    elif driver == "branch_vcs":
        path, status = f"{i}/application.json", "Final"
    elif driver == "mixed_locals":
        path = f"{2*i + int(variant == 'unique'):03d}-{variant}/result.json"
        if variant == "list" and "--series" in entry["script"]:
            reports += 2
        if i == 0:
            reject += ["Wrong", "Missing"]
    elif driver in ("search_clients", "history_clients", "growth_body"):
        path = f"{i:04d}-{variant}/record.json"
        if variant == "increment":
            modules, reject, reports = [], ["Theseus.Applications.Growth.Iteration"], 0
    return path, status, sorted(modules), sorted(reject), reports


def check_extension_input(entry, row, values, point, variant):
    driver, stream = entry["script"][0], entry["stream"]
    require(all(type(v) is int for v in values) and len(values) == (5 if stream in STREAMS else 3),
            "extension draw arity")
    if driver == "renewals":
        actual, expected = row["spec"]["input"], values
    elif driver == "branch_vcs":
        actual, expected = row["case"], dict(family="branch", input=values)
    elif driver == "borrowed":
        actual, expected = row["input"], values
    elif driver == "scoped_clients":
        actual, expected = row["case"], values
        require(row["replay"] == point, "worker key")
    else:
        actual = row["case"]
        if stream in STREAMS:
            expected = dict(zip(STREAMS[stream].split(), values, strict=True))
            if driver == "mixed_locals":
                expected["family"] = variant
                form = ("outer" if expected["order"] >= 2 else "literal") if "--returns" in entry["script"] else None
                series = "--series" in entry["script"] and variant == "list"
                require(row["spec"].get("return_form") == form and row["spec"].get("series", False) is series
                        and row["audited"] == (9 if series else 7), "mixed mode drift")
        else:
            expected = dict(family=stream, shape=values[0], n=values[1], k=values[2])
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"extension input mismatch {driver} {point} {variant}")
    if driver not in {"branch_vcs", "growth_body", "history_clients", "search_clients",
                      "scoped_clients", "renewals"}:
        require(row["point"] == point, "extension point mismatch")
    if driver in SCRIPTS | {"source_views"}:
        require(row["variant"] == variant, "extension layout")
    if driver in ("history_clients", "search_clients"):
        require(row["guard"] is (variant == "guarded") and row["automatic"] is (stream != "mini"),
                "wrong guarded or assisted class")
    if driver in CLIENTS:
        require(row["automatic_client"] is True and row["assisted_body"] is (driver != "circular_clients"),
                "wrong automatic client or assisted body class")
    if driver == "circular_clients":
        require(row["loops"] is (variant == "loop"), "traversal mode")
    if driver == "growth_body":
        require(row["changed"] is (variant == "increment"), "wrong growth control")
    if driver in {"range_proofs", "range_clients"}:
        require(row["kind"] == variant and row["audited"] is True, "range audit")
    if driver == "exception_boundary":
        require(row["strict"] is variant.endswith("stop") and row["constructor"] is variant.startswith("ctor"),
                "boundary class")
    if driver == "source_views":
        require(row.get("rejection") == {"callee": "lookup", "update": "arithmetic"}.get(variant),
                "source selection or arithmetic rejection")
    if driver == "range_proofs":
        require(row["assisted"] is True and row["automatic"] is False, "wrong range class")
    if driver == "condition_proofs":
        logs = {mod: transcript(row["commands"][mod]) for mod in ("Clearing", "SlotUpdate", "Releasing")}
        same(totals(logs), row["conditions"], "condition totals")


def transcript(step, status=0):
    require(type(step["status"]) is type(status) is int and step["status"] == status, "extension command status")
    return step["stdout"] + step["stderr"]


BODY_PIN = 'b19df1eb657f593a4cdfceb121b21adbd24c04c678b1b6bebf8b0de5b861c685'
AUDIT_PIN = '985430250a597e23d9cbe99ec20b119076a98b48b5a8a8cb3cb63c50c95ebde2'
OWNERSHIP_CONTROLS = {
    'MissingOwner': (21, 'ebb87086142c9c4f6cc637444a14e5c5f4f56a8efdd2d2dd410685df319946a4'),
    'OmittedRelease': (16, '2c9b479b1549dfdb9e1b1cdc63aa6a5ce3f9dfa391691172a23e6f0eb7e1ab75'),
}


def check_control(module, log):
    line = OWNERSHIP_CONTROLS[module][0]
    diagnostic = f"{module}.lean:{line}:2: error: Tactic `assumption` failed"
    inventory = "fun j_1 => ScalarMember.owns (samples id root member) j_1 ∨ some j = some j_1"
    if module == "MissingOwner":
        context = ("full : Covers m ((ownerKey j, Entry.owner (Storage.dynamic true) Ty.int n) :: xs) "
                   "fun i => ScalarMember.owns (samples id root member) i ∨ some j = some i "
                   "missing : ¬ownerKey j ∈ List.map Prod.fst xs")
        goal = "⊢ Covers m xs " + inventory
    else:
        context = ("inventory : Expired m (ScalarMember.result m (samples id root member) Ty.int.ptr "
                   "(Value.ptr (baseAddress (some j))) (some j)) 1 " + inventory)
        goal = "⊢ Expired m out 1 (ScalarMember.owns t)"
    flat = " ".join(log.split())
    if (log.count("error:") != 1 or "warning:" in log or log.count("⊢") != 1
            or not log.partition("\n")[0].endswith(diagnostic)
            or "target : Disposable m true Ty.int n (some j)" not in flat
            or context not in flat or not flat.endswith(goal)):
        raise ValueError(f"unexpected {module} rejection")


def check_disposal(row, folder):
    case = row["case"]
    s, n, k = case["shape"], case["n"], case["k"]
    require(row["variant"] == "array" and row["automatic"] is False and row["assisted"] is True
            and row["coalesced"] is True and 0 <= s < 12 and 0 <= n <= 240 and 0 <= k <= 5,
            "array destruction class")
    index = s % k if k else None
    answer = n + (index if k else 6)
    require(row["spec"] == dict(index=index, allowed=[answer], events=[
        ["acquire", "array", k], ["release", "array", k], ["boundary", 0]]), "array model")
    require(re.fullmatch(rf"allocation acquire ([1-9][0-9]*) array {k}\n"
                         rf"allocation release \1 array {k}\nallocation boundary 0\n",
                         row["allocations"]), "array retirement identity")
    header, caller = folder / "adjust.hpp", folder / "case.cpp"
    require(not header.is_symlink() and digest(header) == row["header_sha256"]
            and row["caller_sha256"] == digest(caller), "changed array sources")
    commands = row["commands"]
    same(row["ownership_controls"], list(OWNERSHIP_CONTROLS), "array control inventory")
    for name, (_, pin) in OWNERSHIP_CONTROLS.items():
        same(digest(folder / f"{name}.lean"), pin, "ownership control")
        check_control(name, transcript(commands[name], 1))
    same(digest(folder / "Body.lean"), BODY_PIN, "array proof")
    same(digest(folder / "Audit.lean"), AUDIT_PIN, "array audit")
    for module in ("Library", "Program"):
        src = folder / (module + ".lean")
        require(row["header_sha256"] in src.read_text() and digest(src) == row[module + "_sha256"]
                and transcript(commands["stale-" + module], 1).startswith("Missing or stale translation ")
                and commands["read-" + module]["status"] == 0, "changed array imports")
    line, col = next((i, line.index("delete[]") + 1)
                     for i, line in enumerate(header.read_text().splitlines(), 1) if "delete[]" in line)
    site = f"adjust.hpp:{line}:{col}"
    wrong = transcript(commands["Wrong"], 1)
    require(site == row["control_site"] and site in wrong and wrong.count("error:") == 2
            and "error: Tactic `assumption` failed" in wrong and "error: unsolved goals" in wrong
            and "target : Disposable m false Ty.int 1 q" in wrong
            and "⊢ Disposable (Library.OneField.ending m (samples id root member)) true" in wrong,
            "array policy rejection")
    require(sorted(transcript(commands["kernel"]).splitlines()) == sorted("replaying " + mod for mod in
            ("Library", "Body", "Program", "Link", "Witness", "Audit")), "array replay")


def extension_observations(driver, row, folder, point, d1=None):
    spec, commands = row["spec"], row.get("commands", {})
    if driver == "disposal":
        check_disposal(row, folder)
    if driver == "scoped_clients":
        for tag, history in zip(("CXX-O0", "CXX-O2", "CLANGXX-O0", "CLANGXX-O2"), row["native"], strict=True):
            out = transcript(commands[tag], spec["exit"])
            require(history == [list(map(int, s.split())) for s in out.splitlines()]
                    and history in spec["histories"], "worker history")
        require(type(row["complete_companion"]) is bool, "worker result class")
        return "complete companion" if row["complete_companion"] else "schedules"
    if driver == "exception_boundary":
        result = spec["output"] + "\n"
        require(transcript(commands["fixed"], 5 if row["strict"] else 0) == result
                and transcript(commands["search"]) == "complete\n" + result
                and list(map(int, transcript(commands["native"]).splitlines())) == [spec["native"]]*4,
                "exception observation")
        return "complete"
    if driver == "growth_body" and row["changed"]:
        require("native" not in row, "growth negative executed")
        return "proof control"
    allowed = [spec["answer"]] if driver == "renewals" else spec["allowed"]
    outputs = [f"ok {n}" for n in allowed]
    native = row["native"]
    require(len(native) == 4 and all(type(x) is int for x in native), "extension native inventory")
    category = "complete"
    if "search" in row:
        require(row["fixed"].rstrip("\n") in outputs and row["diagnostics"] == "",
                "extension fixed execution")
        if row["search_status"] == 6:
            require(driver in {"range_clients", "range_proofs", "condition_proofs"}
                    and row["coalesced_complete"] is True and row["search"].startswith("incomplete nodes\n"),
                    "unresolved search cutoff")
            search, category = transcript(commands["coalesced"]), "coalesced retry"
        else:
            require(row["search_status"] == 0, "extension incomplete search")
            search = row["search"]
            if row["coalesced"]:
                category = "coalesced"
    else:
        require(row["complete"] is True and transcript(commands["fixed"]).strip() in outputs
                and list(map(int, transcript(commands["native"]).splitlines())) == native,
                "extension fixed or native observation")
        key = "all"
        if "retry-all" in commands:
            require(driver == "borrowed" and transcript(commands["all"], 6).startswith("incomplete nodes\n"),
                    "unexpected search retry")
            key, category = "retry-all", "larger budget"
        search = transcript(commands[key])
    lines = search.splitlines()
    require(lines[:1] == ["complete"] and sorted(lines[1:]) == sorted(outputs), "extension outcomes")
    outside = [[i, n] for i, n in enumerate(native) if n not in allowed]
    if driver == "argument_orders":
        same(row["outside"], outside, "unrecorded order discrepancy")
        same(row["digest"], digest(folder / "case.cpp"), "argument order source")
        if outside:
            # Narrower than --report-d1. Only the one published replay may recur.
            require(d1 is not None and point == d1["point"] and allowed == [153, 172]
                    and native == [188, 188, 153, 153]
                    and row["digest"] == digest(folder / "case.cpp") == d1["source"],
                    "unclassified order discrepancy")
            return "D1 mismatch"
    require(not outside, "extension native mismatch")
    return category


def check_invocation(script, series):
    if series:
        # Both public proofs must have exactly the same type. The report
        # also regenerates the entire file, including its imports.
        require(script.count("theorem ") == 2, "changed invocation count")
        _, first, second = script.split("theorem ")
        left, _, ordinary = first.partition(":=")
        right, _, folded = second.partition(":=")
        require(left.startswith("client ") and right == "folded " + left.removeprefix("client ")
                and ordinary.split() == ["by", "cpp_client"]
                and folded.split() == "by cpp_series storage start push test end Campaign".split(),
                "changed series or caller invocation")
    else:
        require(re.search(r":=\s*by\s+cpp_client\s+end\s+\w+\s*$", script), "changed caller invocation")


def renewal_rejection(name, log):
    packets = [parse(line) for line in log.splitlines() if line.startswith('{"obligations":')]
    require(log.count("error:") == 1 and "error: unsolved goals" in log
            and len(packets) == 1 and packets[0]["schema"] == packets[0]["remaining"] == 1
            and len(packets[0]["obligations"]) == 1, "renewal rejection")
    goal = packets[0]["obligations"][0]
    route = {"Reserved": "ready", "Missing": "take"}.get(name, "restore")
    require(goal["id"] == "renew." + route and goal["class"] == (
        "lifetime" if name == "Reserved" else "footprint") and
        goal["span"]["first"].startswith("case.cpp:") and goal["assumptions"] and goal["resources"],
        "renewal obligation")
    if route != "restore":
        return
    left, sep, right = " ".join(goal["goal"].split()).partition(" ⊢ ")
    owner = "owner γ a.block Storage.auto Ty.int 1"
    counts = {"WithoutOwner": (0, 1), "LostOwner": (1, 0), "Duplicate": (1, 2), "Stale": (1, 1)}
    require(sep and (left.count(owner), right.count(owner)) == counts[name]
            and "cell γ a (b.generation + 1)" in left and
            ("cell γ a b.generation" if name == "Stale" else "cell γ a (b.generation + 1)") in right,
            "changed renewal frame")


def extension_proofs(driver, folder, row, modules, reject, reports):
    source, program = folder / "case.cpp", folder / "Program.lean"
    require(not source.is_symlink() and not program.is_symlink() and digest(source) in program.read_text(),
            "extension source changed")
    if driver in CLIENTS | {"automatic_owner", "automatic_guard", "mixed_locals", "search_clients"} or (
            driver == "history_clients" and row["automatic"]):
        mod = "Use" if driver in CLIENTS else ("Caller" if driver in {"search_clients", "history_clients"}
                                                else "Open")
        script = (folder / (mod + ".lean")).read_text()
        check_invocation(script, driver == "mixed_locals" and row["spec"].get("series", False))
    commands = dict(row.get("commands", {}))
    if driver == "branch_vcs":
        branch = obj(folder / "record.json")
        require(len(row["routes"]) == 5 and len(set(row["routes"])) == 5, "branch route inventory")
        commands.update(branch["commands"])
    if driver == "growth_body":
        commands = {name.removesuffix(".lean"): cmd for name, cmd in commands.items()}
    if driver == "condition_proofs":
        require(sorted(row["rejected"]) == reject and row["rejected"]["Replay"] == row["rejected"]["Weak"],
                "condition rejection inventory")
    if driver in ("search_clients", "history_clients"):
        prefix = ["stale_source", "edited_id", "stale_header"] if driver == "history_clients" else []
        require(sorted(row["controls"]) == sorted(prefix + reject), "client rejection inventory")
    if driver == "automatic_owner" and reject:
        require(row["controls"] == ["refutation", "wrong caller"], "gated controls")
    require(sorted(p.stem for p in folder.glob("*.olean")) == modules, "extension module inventory")
    if driver == "argument_orders":
        same(digest(folder / "Body.lean"), row["proof_digest"], "order body")
        same(digest(program), row["translation"], "order translation")
        site = f"case.cpp:{len(source.read_text().splitlines()) - 1}:10"
        error = transcript(commands["Wrong"], 1)
        require(site == row["omitted_order"] and site in error and "case checkRight" in error
                and error.count("error:") == 1 and "unsolved goals" in error and "⊢ " in error,
                "omitted order should identify the omitted branch")
        same(transcript(commands["fixed"]), f"ok {row['spec']['allowed'][0]}\n", "first order")
    if driver == "mixed_locals":
        same(sorted(row["replayed"]), modules, "mixed replay names")
        same(sorted(transcript(commands["replay"]).splitlines()),
             ["replaying " + m for m in modules], "mixed named replay")
    count = 0
    for name in modules + reject:
        stem = Path(name.replace(".", "/"))
        source = folder / stem.with_suffix(".lean")
        binary = folder / stem.with_suffix(".olean")
        require(source.is_file() and not source.is_symlink(), f"missing source {source}")
        if name in commands:
            log = transcript(commands[name], int(name in reject))
        else:
            require(driver in SCRIPTS | {"mixed_locals"}, f"missing log {name}")
            log = (folder / stem.with_suffix(".log")).read_text()
        if name in reject:
            require("error:" in log and not binary.exists(), f"missing diagnostic {name}")
            if driver == "renewals":
                renewal_rejection(name, log)
            if driver == "growth_body":
                require("Syntax.rhs" in log and "Eval.lit" in log, "changed increment diagnostic")
            continue
        require(binary.is_file() and not binary.is_symlink() and binary.stat().st_size > 128
                and "error:" not in log, f"missing compiled extension {name}")
        text = source.read_text()
        if "#print axioms " in text:
            namespaces = dict(argument_orders="Orders", borrowed="Views", source_views="Views",
                              scoped_clients="Views", effect_clients="Views", branch_vcs="Check",
                              condition_proofs="Erase", growth_body="Probe", search_clients="Probe")
            count += check_axioms(text, log, namespaces.get(driver, "Campaign"))
    require(count == reports, f"{driver} axiom inventory {count} instead of {reports}")
    if "axiom_reports" in row:
        require(row["axiom_reports"] == reports, "changed axiom count")
    if driver == "growth_body" and not row["changed"]:
        fresh = row["rebuilt"]
        require("Theseus.Applications.Growth.Body" in fresh and "Theseus.Library.Mini.Library" in fresh
                and len(set(fresh)) == len(fresh), "incomplete growth rebuild")
        for name in fresh:
            binary = folder / (name.replace(".", "/") + ".olean")
            require(binary.is_file() and not binary.is_symlink() and not transcript(commands[name]).strip(),
                    "missing rebuilt growth proof")
        modules = fresh + modules
    return modules


def extension_summary(driver, folder, points, records, outcomes):
    n = len(records)
    if driver == "range_proofs":
        data = obj(folder / "samples.json")
        require([p[1] for p in data] == points, "range selector")
        return
    data = obj(folder / "summary.json")
    if driver == "renewals":
        require(data == [[p, True] for p in points] and
                [p[0] for p in obj(folder / "plan.json")["inputs"]] == points, "renewal selector")
        return
    if driver in SCRIPTS:
        require(data == dict(total=n, failures=[]) and
                [p[1] for p in obj(folder / "inputs.json")["cases"]] == points, "script selector")
        return
    require(not data.get("failed", data.get("failures", True)), "extension failures")
    if driver == "argument_orders":
        require(data["report_d1"] is True and [p[0] for p in data["planned"]] == points,
                "argument order labels")
        names = [f"case-{i}" for i in range(n)]
        bad = {name: [[0, 188], [1, 188]] for name, outcome in zip(names, outcomes, strict=True)
               if outcome == "D1 mismatch"}
        same(data["native_mismatches"], bad, "order mismatch entries")
        require(data["recorded_d1"] == list(bad)
                and data["proof_passed"] == names and data["passed"] == [p for p in names if p not in bad],
                "order discrepancy inventory")
        return
    if driver == "disposal":
        require(data["planned"] == [[kind, point, obj(f)["case"]] for kind, point, f in
                zip(("replay", "draw"), points, records, strict=True)], "array draw labels")
    if driver == "mixed_locals":
        require(data["origins"] == dict(replay=2, draw=2) and data["controls"] == 14
                and data["automatic"] == data["first_closed"] == data["planned"] == n, "mixed totals")
    if driver in {"effect_clients", "scoped_clients", "borrowed", "source_views"}:
        require([p[0] for p in data["plan" if driver == "scoped_clients" else "planned"]] == points,
                "extension summary selector")
    if driver == "exception_boundary":
        require([p[1] for p in data["inputs"]] == points and data["planned"] == n, "boundary selector")
    if driver in CLIENTS:
        labels = [[obj(f)["case"], obj(f)["point"]] for f in records]
        if driver == "range_clients":
            for item, f in zip(labels, records, strict=True):
                item.append(obj(f)["kind"])
        require(data["planned"] == labels, "client summary labels")
    if driver in ("growth_body", "branch_vcs", "search_clients"):
        actual = [obj(f)["case"] for f in records]
        if driver == "branch_vcs":
            actual = [case["input"] for case in actual]
        require(data["cases"] == actual[::n//len(points)], "extension case labels")
    if driver in ("history_clients", "condition_proofs"):
        labels = data["cases" if driver == "history_clients" else "tasks"]
        require([r[1] for r in labels] == points, "extension labels")
    expected = n // 3 if driver == "source_views" else n
    passed = data["passed"]
    if type(passed) is int:
        require(passed == expected, "extension passed count")
    else:
        if driver in ("condition_proofs", "branch_vcs"):
            keys = list(range(n))
        elif driver in ("growth_body", "search_clients", "history_clients"):
            keys = [p.parent.name for p in records]
        else:
            keys = [f"case-{i}" for i in range(expected)]
        require(sorted(passed) == sorted(keys), "extension passed keys")


def check_slot(folder, values, entry):
    require(obj(folder / "input.json") == values, "moved header selector")
    events = [parse(line) for line in (folder / "events.jsonl").read_text().splitlines()]
    lib, sel, program, inspect = [x.replace(".", "/") for x in entry["modules"]]
    library = [("stale-library", 1), ("write-library", 0), ("fresh-library", 0)]
    numeric = [("stale-numbers", 1), ("write-numbers", 0), ("fresh-numbers", 0)]
    expected = library + numeric + [(m, 0) for m in (lib, sel, program, inspect, "kernel")]
    expected += 2*(library+[(lib, 0), (sel, 1)])
    same([(tag, row["status"]) for tag, row in events], expected, "moved-site phases")
    for tag, cmd in events:
        if tag.startswith("stale-"):
            require(transcript(cmd, 1).startswith("Missing or stale translation "), "stale slot input")
    rejected = [transcript(cmd, 1) for tag, cmd in events if cmd["status"] and tag.endswith("/Selected")]
    require(len(rejected) == 2 and "Source.size" in rejected[0] and "missing expression" in rejected[1]
            and "C++ site mismatch" in rejected[1] and not any("timeout" in x for x in rejected),
            "moved header rejection")
    outputs, = [transcript(cmd) for tag, cmd in events if tag == "kernel"]
    require(sorted(outputs.splitlines()) == sorted("replaying " + s for s in entry["modules"]),
            "moved header replay")
    audit, = [transcript(cmd) for tag, cmd in events if tag == "Inspect"]
    require(check_axioms((folder / "good/Inspect.lean").read_text(), audit, "Probe") == entry["reports"],
            "moved header audit")
    for name in entry["modules"]:
        for ext in (".lean", ".olean"):
            f = folder / "good" / (name.replace(".", "/") + ext)
            require(f.resolve(strict=True) == f and f.is_file() and f.stat().st_size, "missing site file")


def paired_while(c, entry, base, env, values, points, folder):
    raw = yield from c.call("fuzz/target/debug/examples/proofs", "draw", "list", **env)
    lists = [list(map(int, line.split())) for line in raw.read_text().splitlines()]
    report = yield from c.call(*PY, "fuzz/while_vcs.py", "--report", folder, **env)
    tamper = yield from c.call(*PY, "fuzz/test_while_vcs.py", folder, **env)
    require("11 stale while records rejected" in tamper.read_text().splitlines(), "while sensitivity")
    settings = dict(seed=entry["seed"], tests=1, replay=entry["replay"])
    require(obj(folder / "settings.json") == settings and len(lists) == len(points) == 2,
            "wrong paired while selectors")
    rows = []
    names = entry["modules"]
    for i, point in enumerate(points):
        name, kind = f"pair-{i:04d}", "draw" if i else "replay"
        path = folder / name
        data = obj(path / "record.json")
        require((data["kind"], data["key"]) == (kind, point)
                and set(data["rejected"]) == set(entry["reject"])
                and sum(data["audits"].values()) == entry["reports"], "incomplete while pair")
        rows.append(dict(name=name, kind=kind, key=point, record=digest(path / "record.json")))
        for family, module, draw in (("search", "WhileSearch", values[i]), ("list", "WhileDrain", lists[i])):
            shape, n, k = draw
            arm = data[family]
            require(arm["case"] == dict(family=family, shape=shape, n=n, k=k)
                    and arm["native"] == arm["spec"]["allowed"] * 4
                    and data[module] == dict(attempted=16, closed=3, assisted=13), "wrong while arm")
        for control in entry["reject"]:
            row = data["rejected"][control]
            require("error: unsolved goals" in transcript(data["commands"][control], 1)
                    and row["id"] == "while.progress" and ".rank b < " in row["goal"], "rank control")
        replay = yield from c.call("leanchecker", "-v", *names, LEAN_PATH=str(path) + os.pathsep + base)
        require(sorted(replay.read_text().splitlines()) == sorted("replaying " + m for m in names),
                "while kernel replay inventory")
    summary = dict(rows=rows, pairs=2, programs=4, native=16, audited=16, modules=20,
                   controls=4, generated=64, initial=12, assisted=52)
    require(obj(folder / "summary.json") == summary == parse(report.read_text().splitlines()[-1]),
            "while ledger or regenerated report")
    return dict(points=points, cases=4, modules=20, reports=16, rejected=4, native=16,
                generated=64, initial=12, assisted=52, observations={"matched": 4})


def extension_batch(c, entry, base):
    driver, *args = entry["script"]
    stream, seed, replay = entry["stream"], entry["seed"], entry["replay"]
    env = dict(EPHYRA_SEED=seed, EPHYRA_TESTS=1, EPHYRA_REPLAY=replay)
    selector = [stream, "draw"] if stream in STREAMS else ["proofs", "draw", stream]
    points = [replay, f"{seed}:0"]
    raw = yield from c.call("fuzz/target/debug/examples/" + selector[0], *selector[1:], **env)
    values = [list(map(int, line.split())) for line in raw.read_text().splitlines()]
    require(len(values) == 2 and all(len(a) == (5 if stream in STREAMS else 3) for a in values),
            "extension draw arity")
    if driver == "slot_sites":
        for i, point in enumerate(points):
            work = c.out / f"moved-{i}"
            yield from c.call(*PY, "-c", c.slot_run, work, point)
            check_slot(work, values[i], entry)
        return dict(points=points, cases=2, modules=8, reports=4, rejected=4, native=0,
                    observations={"proof only": 2})
    log = yield from c.call(*PY, f"fuzz/{driver}.py", *args, **env)
    folders = [Path(s) for s in log.read_text().splitlines() if s.startswith(str(c.out / "tmp") + "/")
               and Path(s).parent == c.out / "tmp" and Path(s).is_dir()]
    require(len(folders) == 1 and not folders[0].is_symlink(), "extension evidence directory")
    folder, = folders
    c.claim(folder)
    require(digest(folder / "theseus") == c.cli, "changed extension CLI")
    if driver == "while_vcs":
        return (yield from paired_while(c, entry, base, env, values, points, folder))
    if driver == "mixed_locals":
        report = yield from c.call(*PY, "fuzz/mixed_locals.py", *args, "--report", folder, **env)
        require(parse(report.read_text().splitlines()[-1]) == obj(folder / "summary.json"),
                "mixed independent report")
    modules = rejected = reports = 0
    records, outcomes, decisions = [], [], []
    for i, (point, draw) in enumerate(zip(points, values, strict=True)):
        for variant in entry["variants"]:
            path, status, names, controls, count = variant_plan(entry, i, variant)
            path = folder / path
            require(path.is_file() and not path.is_symlink() and not path.parent.is_symlink(),
                    f"missing extension evidence {path}")
            records.append(path)
            row = obj(path)
            require(row["stage"] == status and "error" not in row, f"incomplete {path}")
            check_extension_input(entry, row, draw, point, variant)
            outcomes.append(extension_observations(driver, row, path.parent, point, c.d1 if i == 0 else None))
            if driver == "argument_orders":
                decisions.append(dict(origin=("replay", "draw")[i], point=point, record=digest(path),
                                      source=digest(path.parent/"case.cpp"), native=row["native"],
                                      allowed=row["spec"]["allowed"], outside=row["outside"], proofPassed=True,
                                      matched=not row["outside"], decision=outcomes[-1]))
            if driver == "growth_body":
                c.growth(row, path.parent)
            names = extension_proofs(driver, path.parent, row, names, controls, count)
            if names and driver != "mixed_locals":
                # Isolate modules such as Program that can share a name across cases.
                replay_log = yield from c.call("leanchecker", "-v", *names, LEAN_PATH=str(path.parent) + os.pathsep + base)
                require(sorted(replay_log.read_text().splitlines()) == sorted("replaying " + m for m in names),
                        "extension kernel inventory")
            modules += len(names)
            reports += count
            rejected += len(controls)
    require(sorted(folder.glob(("*/" if driver == "source_views" else "") + "*/" + records[0].name))
            == sorted(records), "unexpected extension records")
    extension_summary(driver, folder, points, records, outcomes)
    n = len(records)
    return dict(points=points, cases=n, modules=modules, reports=reports, rejected=rejected,
                native=4*(n-outcomes.count("proof control")), observations=dict(Counter(outcomes)),
                orderDecisions=decisions)


def fixed_replays(tmp):
    expected = {"queue": 5, "ring": 5, "reverse": 9}
    receipts = list(tmp.glob("fixed-client-*/*/replay.json"))
    require(len(receipts) == len(expected), "fixed replay denominator")
    seen = set()
    for receipt in receipts:
        saved = obj(receipt)
        family = saved["family"]
        require(family in expected and family not in seen and saved["status"] == "pass",
                "missing or repeated fixed replay")
        seen.add(family)
        root = receipt.parent
        modules = set("Program Use Linked Witness Audit".split())
        if family == "reverse":
            modules.update("Adapter Body AdapterAudit LinkAudit".split())
        require(modules == saved["files"].keys() == saved["graph"].keys()
                and len(modules) == expected[family], "fixed replay inventory")
        for name, entry in saved["files"].items():
            sub = "000-reverse" if family == "reverse" else "000"
            require(entry["directory"] == sub and saved["graph"][name]["constants"] > 0 and
                    all(digest(root / sub / f"{name}.{ext}") == entry[f"{ext}_sha256"]
                        for ext in ("lean", "olean")), f"fixed module drift {family}/{name}")
        require(len(saved["stages"]) == 2, "missing replay stage")
        for stage, tag in zip(saved["stages"], ["inventory.log", "kernel.log"], strict=True):
            require(stage["status"] == 0 and stage["log"] == tag and
                    stage["log_sha256"] == digest(root / tag), "fixed replay transcript")
        require(saved["stages"][1]["command"] == ["leanchecker", "-v", *sorted(modules)]
                and sorted((root / "kernel.log").read_text().splitlines()) ==
                sorted("replaying " + m for m in modules), "fixed kernel replay")


def check_ordinary_extensions(log, group):
    # Cross-check the other moved header and deterministic companion cases
    # in the sealed ordinary suite. These do not contribute generated rows.
    required = {
        "collections": [
            "Checked 8 dedicated cpp_client declarations",
            "Checked 3 fixed client fixtures, 19 replayed modules, 21 axiom reports and 9 intended rejections"],
        "sources": [
            "Search moved header, transitive freshness, caller, link, witness, specialization and operator checked",
            "3 methods x 4 selections, 2 controls"],
        "conditions": [
            "While checks ", "Verified loop, assignment, both exits and controls ",
            "nested paths, lexical exits, bounds, wrong result and replay checked at two locations",
            "Checked decreasing callback, open client, link, witness and six controls"],
        "owners": [
            "two traversals with reuse and equal payloads reached exactly 0",
            "Checked both cpp_series exits, five rejections, counts, list link, witnesses and replay"],
    }
    if group in required:
        text = log.read_text()
        for label in required[group]:
            require(text.count(label) == 1, f"missing or repeated ordinary check {label}")
