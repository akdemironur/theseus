"""Verify trial evidence and price the sealed packages with the launch lexer."""
import argparse
from collections import Counter
from dataclasses import asdict
import json
from pathlib import Path
import re

import prune as p


def read(file):
    return json.loads(file.read_text())


def spelling(text, suffix=".lean"):
    return {"lines": len(text.splitlines()), "tokens": len(p.WORD.findall(p.strip_comments(text, suffix)))}


def role(key):
    if key.startswith("Check"):
        return "control"
    if key.endswith("Witness"):
        return "witness"
    if key.endswith(("Link", "OwnerLaunch")):
        return "link"
    if key.endswith(("Results", "Exact", "Compat")):
        return "adequacy"
    if key.endswith(("LaunchA", "LaunchB", "ClientA", "ClientB", "ClientC", "Caller")):
        return "client"
    return "operation"


def categories(key, lines):
    # A mixed theorem/one-line proof counts as proof. Imports and scope
    # scaffolding count as adapters. Assign every physical line once.
    labels = ["adapter"] * len(lines)
    inside = "adapter"
    for i, text in enumerate(lines):
        if re.match(r"^(?:private )?(theorem|example)\b", text):
            inside = "spec"
        if text.startswith(("end ", "namespace ", "variable ", "open ", "omit ")):
            inside = "adapter"
        if inside == "spec" and ":=" in text:
            body = text.rsplit(":=", 1)[1].strip()
            labels[i] = "spec" if body in ("", "by") else "proof"
            inside = "proof"
        else:
            labels[i] = inside
    # Mixed hint/proof lines are fully charged to the mechanical category.
    ranges = {
        "TrialScan": [(20, 24, "model"), (26, 33, "invariant"), (35, 38, "spec")],
        "TrialTraversal": [(13, 33, "spec"), (39, 43, "model"), (44, 46, "representation"),
                           (47, 49, "invariant"), (52, 56, "model")],
        "TrialRegistration": [(7, 7, "hint"), (10, 10, "hint")],
    }
    for start, stop, tag in ranges.get(key, ()):
        labels[start-1:stop] = [tag] * (stop+1-start)
    for e in p.ENTRIES:
        if key == e.module:
            labels[e.line-1] = "hint"
    return labels


def charge(files, edits):
    """Map every surviving physical line to its original coordinate."""
    records = {}
    for key, module in files.items():
        original = p.source(module).read_text()
        raw = original.splitlines(True)
        labs = categories(key, raw)
        for e in edits:
            if e.module == key:
                raw[e.line-1] = raw[e.line-1].replace(e.remove, "")
        author = "".join(raw)
        counts = [len(p.WORD.findall(line)) for line in p.strip_comments(author, ".lean").splitlines()]
        kept = [i for i, line in enumerate(raw) if line]
        p.require(len(kept) == len(counts), key)
        costs = Counter()
        spans = []
        for i, n in zip(kept, counts, strict=True):
            cat = labs[i]
            for name in (cat, "U", "M" if cat in ("proof", "adapter", "hint") else None):
                if name:
                    costs[name+".lines"] += 1
                    costs[name+".tokens"] += n
            if not spans or spans[-1][2] != cat or spans[-1][1] != i:
                spans.append([i + 1, i + 1, cat])
            else:
                spans[-1][1] += 1
        p.require(spelling(author) == {"lines":costs["U.lines"], "tokens":costs["U.tokens"]},
                  "lexical union mismatch")
        records[key] = {"path": str(p.source(module).relative_to(p.ROOT)),
                        "role": role(key), "spans": spans, "cost": costs}
    return records


def profile(file):
    # Lean 4.37.1 exports IO.getNumHeartbeats through a millisecond
    # serializer. Ignore synthetic frontend wall-clock endpoints.
    windows = []
    for thread in read(file)["threads"]:
        times = thread["samples"]["time"]
        if thread["isMainThread"]:
            times = times[1:-1]
        if times:
            windows.append({"thread":thread["name"], "spanRaw":(max(times)-min(times)) / 1000})
    return windows


def validate(folder, name):
    rec = read(folder / (name+".json"))
    p.require(p.sha(folder/(name+".log")) == rec["log"] and not rec["timeout"], name)
    obj = folder / (name+".olean")
    if "artifact" in rec:
        p.require(rec["artifact"] == p.sha(obj) and rec["bytes"] == obj.stat().st_size, name)
    if "heartbeatTrace" in rec:
        trace = folder/(name+".profile")
        p.require(p.sha(trace) == rec["heartbeatTrace"], name)
        rec["tracedWindows"] = profile(trace)
    return rec


def unions(files, costs):
    adjacency = {k:set(re.findall(r"^import (\w+)$", src, re.M)) & files.keys()
                 for k, src in files.items()}
    result = {}
    for key in files:
        seen = {key}
        todo = [key]
        while todo:
            fresh = adjacency[todo.pop()] - seen
            seen.update(fresh)
            todo.extend(fresh)
        total = Counter()
        for dep in seen:
            total.update(costs[dep]["cost"])
        result[key] = {"dependencies":sorted(seen), "union":total}
    return result


def summary(folder, package, original):
    edits = [p.Entry(**e) for e in read(folder/"budget.json")["edits"]]
    base = p.materialize(package, edits)
    accepted = not (folder/"rejected.json").exists()
    files = [(key, folder/(key+".lean")) for key in package]
    for key, file in files:
        if accepted or file.exists():
            p.require(file.read_text() == base[key], "stale materialization")
    commands = {f.stem:validate(folder, f.stem) for f in folder.glob("*.log")}
    p.require(all(v["timeoutSeconds"] == p.TIMEOUT for v in commands.values()), "budget mismatch")
    for key, file in files:
        if file.exists():
            cmd = commands[key]
            p.require(cmd["args"][-1] == str(file) and cmd["args"][:2] == ["lean","-j1"]
                      and cmd["leanPath"].split(":")[0] == str(folder), "unbound proof module")
    expected = ([e for e in p.ENTRIES if e.module in package and not e.failure] if
                folder.name == "retained-union" else
                [e for e in p.ENTRIES if e.label == folder.name and e.module in package])
    p.require(edits == expected, "unmatched trial")
    p.require(accepted == (not any(e.failure for e in edits)), "wrong trial outcome")
    if not accepted:
        case, = edits
        p.require(commands[case.module]["status"] == 1 and case.failure and
                  case.failure in (folder/(case.module+".log")).read_text(), case.label)
    else:
        p.require(read(folder/"receipt.json") == original, "surface change")
        p.require("changed observable" in read(folder/"observable.json")["rejected"], folder)
        bad = {"MissingCharge", "StuckRank"} if package == p.SCAN else {"Smuggled"}
        p.require(set(k for k, v in commands.items() if v["status"]) == bad, folder)
        audit = folder.parent.name.title()+"Audit"
        support = {"KernelDeps": p.source(p.TEST+"KernelDeps"), "PruneAudit":p.HERE/"PruneAudit.lean",
                   audit: p.HERE/(audit+".lean")}
        for name, file in support.items():
            p.require((folder/(name+".lean")).read_bytes() == file.read_bytes(), "changed audit")
        p.require("kernel" in commands and set(package) <= commands.keys(), folder)
        p.require(sorted((folder/"kernel.log").read_text().splitlines()) ==
                  sorted("replaying "+m for m in package), "incomplete replay")
        required = ({"MissingCharge":"case vc.«while.cost».cost","StuckRank":"0 < 0"}
                    if package == p.SCAN else {"Smuggled":"registration drift in cpp_operation"})
        for key, reason in required.items():
            p.require(commands[key]["status"] == 1 and reason in (folder/(key+".log")).read_text(),
                      "wrong reason "+key)
        def emitted(name):
            return [json.loads(x) for x in (folder/(name+".log")).read_text().splitlines()
                    if x.startswith('{"')]
        scan = emitted("TrialScan") if package == p.SCAN else []
        p.require(p.receipt(emitted(audit), scan) == original, "receipt/log mismatch")
        p.integrity(package, edits, {key:f.read_text() for key, f in files})
    measured = charge(package, edits)
    scope = Counter()
    roles = {}
    for k, row in measured.items():
        scope.update(row["cost"])
        roles.setdefault(row["role"], Counter()).update(row["cost"])
        row["emitted"] = spelling(base[k])
    expanded = {}
    if accepted:
        audit = folder/(folder.parent.name.title()+"Audit.log")
        for line in audit.read_text().splitlines():
            if not line.startswith('{"declarations":'):
                continue
            r = json.loads(line)
            ds = r["declarations"]
            expanded[r["module"]] = {"declarations":len(ds),
                "typeNodes":sum(d["typeNodes"] for d in ds), "valueNodes":sum(d["valueNodes"] for d in ds)}
    return {"accepted":accepted,"scope":scope,"roles":roles,"modules":measured,
            "pricedAs":"complete" if accepted else "attempted input only",
            "perRoot":unions(base, measured),
            "expanded":expanded, "commands":commands,
            "changedTokens":sum(spelling(e.remove)["tokens"] for e in edits),
            "elapsedNs":sum(c["elapsedNs"] for c in commands.values()),
            "objectBytes":sum(c.get("bytes",0) for c in commands.values()),
            "generatedFiles":{f.name:spelling(f.read_text()) for f in folder.glob("*.lean")}}


def account(case):
    p.require(p.inputs() == read(case/"inputs.json"), "stale environment")
    imports = {f.stem:validate(case,f.stem) for f in case.glob("import-*.log")}
    p.require(len(imports) == len(list(p.sources())) and all(not r["status"] for r in imports.values()),
              "import evidence")
    results = {}
    verdict = read(case/"accepted.json")
    for task, package in p.PACKAGES.items():
        folder = case/task
        baseline = read(folder/"original"/"receipt.json")
        trials = {f.name:summary(f,package,baseline) for f in sorted(folder.iterdir()) if f.is_dir()}
        original, union = trials["original"], trials["retained-union"]
        edits = [e for e in p.ENTRIES if e.module in package]
        p.require(set(trials) == {"original", "retained-union", *(e.label for e in edits)}, task)
        retained = [e for e in edits if trials[e.label]["accepted"]]
        p.require([asdict(e) for e in retained] ==
                  read(folder/"retained-union"/"budget.json")["edits"], "missing retained edit")
        p.require(original["accepted"] and union["accepted"] and
                  verdict[task]["removedHints"] == [e.label for e in retained], task)
        for label in ("M","U"):
            key = label+".tokens"
            p.require(original["scope"][key]-union["scope"][key] == union["changedTokens"],
                      "charge moved outside deletion spans")
        results[task] = trials
    fixed = {str(f.relative_to(p.ROOT)):spelling(f.read_text(),f.suffix)
             for f in [p.ROOT/f for f in p.inputs() if f.endswith((".hpp",".cpp",".lean",".py"))]}
    infrastructure = {f.name:spelling(f.read_text(),f.suffix)
                      for f in sorted(p.HERE.iterdir()) if f.suffix in {".py",".lean"}}
    # Include the whole local study machinery in the sensitivity denominator.
    # The inventory count excludes generated duplicates, as do the individual
    # family unions. The source manifestations remain separately inspectable.
    for name, cost in infrastructure.items():
        fixed[str((p.HERE / name).relative_to(p.ROOT))] = cost
    all_in = Counter()
    groups = {}
    for key, charge in fixed.items():
        family = ("cpp" if key.endswith((".cpp",".hpp")) else
                  "generated" if key in [str(p.source(m).relative_to(p.ROOT))
                                        for _,m,_,_ in p.sources()] else
                  "pruning" if key.startswith("tests/framework/pruning/") else "retained")
        groups.setdefault(family,Counter()).update(charge)
        all_in.update(charge)
    final = all_in.copy()
    for trials in results.values():
        for unit in ("lines","tokens"):
            final[unit] -= trials["original"]["scope"]["U."+unit] - trials["retained-union"]["scope"]["U."+unit]
    return {"trials": results, "imports": imports, "infrastructure": infrastructure,
            "machineInputs":{"pricerSha256":p.sha(Path(__file__)), "decisionSha256":p.sha(p.HERE/"prune.py")},
            "wholeModuleTotals":{"original":all_in,"retainedUnion":final,"originalCategories":groups},
            "fixedInputSensitivity":fixed, "applicationClass":"interactive",
            "files":{str(f.relative_to(case)):p.sha(f) for f in sorted(case.rglob("*")) if f.is_file()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    p.require(not args.report.resolve().is_relative_to(args.case.resolve()), "report must be external")
    p.write(args.report, account(args.case.resolve()))
