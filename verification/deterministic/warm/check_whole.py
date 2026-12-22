"""Reconcile every command after imports for the public Count and Reset edits."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import jobcost
import whole as w
from whole import prior, ranked, src
from check import CASES, COSTS, canonical, digest, inventory, nat, parse, read, require, same, text
from check_observer import commands as observer_commands, c

PREFIX = "Lean.Parser.Command."
TAGS = {"/-!": "moduleDoc", "noncomputable": "section", "open": "open", "namespace": "namespace",
        "#print": "printAxioms", "end": "end", "def": "declaration", "local": "biCmd"}
SUPPORT = ["support/RankCount.olean", "support/RankReset.olean", "libraries/MaintenanceClient.olean",
           *("libraries/tests/framework/" + n + ".olean" for n in ("AuditModules", "AuditParts", "KernelDeps"))]


def support(base):
    canonical(base)
    require(":" not in str(base), "incorrect support path")
    stamp = prior.support(base, base / "original" / src.LIB)
    for case in CASES:
        name = "Rank" + case.name + ".lean"
        same(digest(base / "support" / name), digest(ranked.SRC / name), "rank source")
    libs = base / "libraries"
    expected = [k[10:] for k in SUPPORT if k.startswith("libraries/")]
    same(sorted(str(p.relative_to(libs)) for p in libs.rglob("*") if p.is_symlink() or not p.is_dir()),
         sorted(expected), "library closure")
    return dict(base=str(base), stamp=stamp, dependencies={k: digest(base / k) for k in SUPPORT})


def layout(case, source):
    """Only the two reviewed source forms. Recover byte spans independent of command logs."""
    chunks = []
    cursor = 0
    for line in source.splitlines(keepends=True):
        if line.strip() and not line.startswith(b" "):
            if line.startswith((b"-- ", b"import ")):
                require(not chunks, "late import or proposal")
            else:
                require(line.startswith((b"cost_cmd ", b"cost_theorem ")), "unmeasured command")
                chunks.append(cursor)
        cursor += len(line)
    kinds = "moduleDoc section namespace open open open".split()
    if case.side == "B":
        kinds.append("biCmd")
    kinds += "proof printAxioms end namespace open declaration proof printAxioms end end".split()
    same(len(chunks), len(kinds), "command count")
    result = []
    for start, end, expected in zip(chunks, chunks[1:] + [cursor], kinds, strict=True):
        command = source[start:end].rstrip()
        stop = start + len(command)
        if expected == "proof":
            require(command.startswith(b"cost_theorem "), "missing theorem")
            kind = "proof"
        else:
            require(command.startswith(b"cost_cmd "), "missing command")
            start += len(b"cost_cmd ")
            name = TAGS.get(source[start:stop].split()[0].decode())
            same(name, expected, "command kind")
            kind = "Iris.biCmd" if name == "biCmd" else PREFIX + name
        result.append((kind, start, stop))
    return result


def extra(case, data, location):
    kind, at, end = location
    start, stop = data["start"], data["stop"]
    require(nat(start) and nat(stop) and start < stop < 2**53, "command interval")
    name, labels = None, []
    if kind == PREFIX + "declaration":
        name = "Observers.site" + case.side
        labels = [f"typechecking declarations [{name}{suffix}]" for suffix in ("._proof_1", "._proof_2", "")]
    events = data["intervals"]
    require(isinstance(events, list) and len(events) == len(labels), "site kernel coverage")
    checked, last = 0, start
    for e in events:
        a, b = e["start"], e["stop"]
        same(e, dict(start=a, stop=b), "kernel interval")
        require(nat(a) and nat(b) and last <= a < b <= stop, "kernel order")
        checked, last = checked + b - a, b
    same(data, dict(schema="theseus.module-command/1", kind=kind, atByte=at, endByte=end, name=name,
                    start=start, stop=stop, kernelLabels=labels, intervals=events,
                    raw=stop-start, checking=checked, elaboration=stop-start-checked), "command accounting")
    return data


def measure(case, arm, source, log):
    require(arm in w.ARMS, "unknown arm")
    locations = layout(case, source)
    rows, proofs, commands = log.splitlines(), [], []
    same(len(rows), len(locations) + 2 + int(arm != "subproof"), "unclaimed output")
    i, last = 0, 0
    for kind, at, end in locations:
        if kind == "proof" and not proofs and arm != "subproof":
            proofs.append(rows[i])
            i += 1
        if kind == PREFIX + "printAxioms":
            proofs.append(rows[i])
            i += 1
        raw = parse(rows[i])
        if kind == "proof":
            proofs.append(rows[i])
        else:
            extra(case, raw, (kind, at, end))
        require(nat(raw["start"]) and nat(raw["stop"]) and last <= raw["start"], "command overlap")
        last = raw["stop"]
        commands.append(raw)
        i += 1
    same(i, len(rows), "unclaimed output")
    code = "\n".join(proofs)
    if arm == "direct":
        _, pair, attempts = c.records(code, case, "resolve")
    else:
        checked = observer_commands(code, case, arm)
        pair, attempts = checked["commands"], checked["attempts"]
    rest = [x for x in commands if x["schema"] == "theseus.module-command/1"]
    sums = {k: sum(p["costs"][k] for p in pair) + sum(row.get(k, 0) for row in rest) for k in COSTS}
    same(sums["raw"], sums["search"] + sums["checking"] + sums["elaboration"], "cost partition")
    span = last - commands[0]["start"]
    require(span >= sums["raw"], "negative gap")
    return dict(totals=sums, attempts=attempts, parent=pair[0], getter=pair[1], extra=rest,
                gaps=span-sums["raw"], span=span)


def audit(name, log):
    if name in {"GetterAudit", "GetterLinks"}:
        same(log.splitlines(), [f"'Maintenance.{m}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                                for m in ("linksA", "linksB", "rejectA", "rejectB")], "getter evidence")
    elif name == "Retained":
        siblings = [("Count.Counter.", ["assign", "read", "target"], 9978),
                    ("OwnerReset.Replace.", ["revised", "capture", "dropSaved", "assign", "newExit"], 46182)]
        same([parse(line) for line in log.splitlines()], [
            dict(module="Measured" + case.name, parent=case.roots()[0], sourceArgument=8, bytes=size,
                 changedSibling=[ns + x for x in uses], expression="exported lambda applied to #3",
                 rejected=["beta substitute", "unused binding"])
            for case, (ns, uses, size) in zip(CASES, siblings, strict=True)], "retained application")
    elif name == "RankAudit":
        same(log.splitlines(), [case.namespace + ".oldRanking at Checked.mk[9], consumed at exchange[8], "
                               "rejected reflexive and unused-certificate controls" for case in CASES], "rank evidence")
    else:
        same(log, "", "unexpected audit log " + name)


def readers(out, env, *, measured=False):
    """Reconstruct ordered commands and artifacts without executing any recorded argv."""
    require(Path(env["HOME"]).is_absolute() and all(Path(p).is_absolute() for p in env["PATH"].split(":")),
            "nonabsolute command environment")
    common = dict(HOME=env["HOME"], PATH=env["PATH"], LC_ALL="C.UTF-8", LEAN_NUM_THREADS="1",
                  ELAN_TOOLCHAIN=text(src.ROOT / "lean-toolchain").strip())
    records, inputs, objects, replayed = {}, {}, {}, {}

    def invoke(folder, tag, cwd, argv, lean_path):
        logs = out / (folder + "-logs")
        stem = logs / tag
        expected = dict(common, LEAN_PATH=lean_path) if lean_path else common
        command = dict(args=list(map(str, argv)), cwd=str(cwd), env=expected, timeout=240)
        raw = read(stem.with_suffix(".status"))
        observed, status = jobcost.successful(read(stem.with_suffix(".cmd")), raw, measured=measured)
        same(observed, command, "invocation " + tag)
        elapsed = status["elapsedNs"]
        stdout = text(stem.with_suffix(".stdout"))
        same(text(stem.with_suffix(".stderr")), "", "stderr " + tag)
        same(status, dict(command, code=0, stdout=sha256(stdout.encode()).hexdigest(),
                          stderr=sha256(b"").hexdigest(), elapsedNs=elapsed), "status " + tag)
        records.setdefault(folder, {})[tag] = raw
        return stdout

    def unit(folder, target, module, path):
        obj = target / (module + ".olean")
        with c.regular(obj).open("rb") as f:
            same(f.read(14).hex(), b"olean\x04\x014.37.1\0".hex(), "object " + module)
        objects[str(obj.relative_to(out))] = digest(obj)
        return invoke(folder, module, target, w.compile_args(target, module), path)

    def replay(folder, cwd, path, names):
        log = invoke(folder, "replay", cwd, ["leanchecker", "-v", *names], path)
        same(sorted(log.splitlines()), sorted("replaying " + n for n in names), "replay " + folder)
        replayed[folder] = names

    def sources(root, expected):
        names = [Path(n).stem for n in expected if n.endswith(".lean")]
        hashes = inventory(root, [*expected, *(n + ".olean" for n in names)])
        inputs[root.name] = {n: hashes[n] for n in expected}
        for leaf, data in expected.items():
            require((root / leaf).read_bytes() == data, "different source " + leaf)
        return names

    return invoke, unit, replay, sources, records, inputs, objects, replayed


def complete(out, roots, records, sequence):
    """Require the declared chronology as well as every log in each folder."""
    same(sorted(sequence), sorted((folder, tag) for folder, jobs in records.items() for tag in jobs),
         "command inventory")
    jobcost.serial(records[f][tag] for f, tag in sequence)
    for folder, jobs in records.items():
        inventory(out / (folder + "-logs"), [tag + "." + ext for tag in jobs
                                            for ext in ("cmd", "status", "stdout", "stderr")])
    same(sorted(p.name for p in out.iterdir()), sorted(roots), "unexpected trial entry")


def report(base, out):
    """Use direct paths supplied by the caller. No command from a log is executed."""
    canonical(out)
    stamp = support(base)
    same(read(out / "support.json"), stamp, "support identity")
    roots = ["meter", "meter-logs", "support.json"]
    meter, shared = out / "meter", base / "support"
    env = read(out / "meter-logs/ModuleCost.cmd")["env"]
    invoke, unit, replay, sources, records, inputs, objects, replayed = readers(out, env)
    results = {}
    sources(meter, {"ModuleCost.lean": (ranked.SRC / "ModuleCost.lean").read_bytes()})
    same(unit("meter", meter, w.METER, str(shared)), "", "meter diagnostics")
    replay("meter", meter, w.search(meter, shared), [w.METER])
    for arm in w.ARMS:
        target, checks = out / arm, out / (arm + "-checks")
        roots.extend([arm, arm + "-checks", arm + "-logs"])
        files = w.inputs(base, arm)
        same(sources(target, files), list(src.NAMES), "consumer set")
        results[arm] = {}
        for case in CASES:
            mod = "Measured" + case.name
            code = files[mod + ".lean"]
            log = unit(arm, target, mod, w.search(meter, shared))
            results[arm][case.name] = measure(case, arm, code, log)
        path = w.search(checks, target, meter, shared, base / "libraries")
        audits = sources(checks, w.audit_files(target, arm))
        for mod in audits:
            audit(mod, unit(arm, checks, mod, path))
        replay(arm, checks, path, [*src.NAMES, *audits])
        if arm != "direct":
            for case in CASES:
                log = invoke(arm, "goals" + case.name, src.ROOT, w.compare_args(out, case, arm), None)
                same(log.splitlines(), case.roots(), "statement equality")
    complete(out, roots, records, [(f, tag) for f, jobs in records.items() for tag in jobs])
    return dict(schema="theseus.edited-command-observation/1", support=stamp, inputs=inputs, records=records,
                objects=objects,
                replay=replayed, measurements=results, acceptance=False, trials=1)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ranked", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--against", type=Path)
    args = cli.parse_args()
    result = report(args.ranked, args.out)
    if args.against:
        same(result, read(args.against), "retained observation")
    print(json.dumps(result, sort_keys=True, indent=2))
