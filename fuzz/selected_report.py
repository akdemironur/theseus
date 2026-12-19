"""Validate positive, assisted and rejected evidence for selected_clients."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import shutil
import subprocess

from comparison_cases import DENOMINATORS, frozen
from comparison_validation import (observations, read, regenerate, require, same, successful_lean,
                                   versions)
from framework_measure import explicit_invocation
from proof_campaign import ROOT, HEADERS, check_axioms, draws, translate
from source_views import digest
import selected_clients as driver
import array_clients as arrays
import automatic_owner as owner
import borrowed_clients as queue
import circular_clients as ring
import history_clients as history


def plan(summary):
    args = summary["selection"]
    same(sorted(args), ["direct", "family", "frozen", "point"], "options")
    require((args["direct"], args["frozen"]) in [(False, True), (True, False)], "unsupported arm")
    families = args["family"] or driver.FAMILIES
    require(len(set(families)) == len(families) and set(families) <= set(driver.FAMILIES),
            "incorrect family selection")
    cases = []
    for family in families:
        if args["direct"]:
            require(not args["point"], "unexpected direct point")
            cases.extend((case, key, kind) for kind, key, case in draws(family))
        else:
            cases.extend((case, key, "edge" if key.startswith("edge-") else "draw")
                         for case, key in frozen(family, args["point"]))
    require(cases, "empty plan")
    same(summary["planned"], [driver.inputs(c, key) for c, key, _ in cases], "plan")
    return cases


def translation(temp, original, case, controls):
    family = case.family
    cpp = case.render("source")
    same((original / "case.cpp").read_text(), cpp, "C++ input")
    temp.mkdir()
    (temp / "case.cpp").write_text(cpp)
    header = HEADERS[family]
    files, nested = [header], []
    flags = ["--link", header]
    if family in ("unique", "list"):
        flags += ["--declarations"]
    if family == "ring":
        ring.pin(ROOT)
        flags = list(ring.LINK)
        files.append(ring.SELECTION)
    if family == "refarray":
        flags += ["--include", arrays.INCLUDE]
        files.extend(arrays.NESTED)
        nested = [temp / n for n in arrays.NESTED]
    for path in files:
        dest = temp / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, dest)
        require(dest.read_bytes() == (original / path).read_bytes(), f"changed {path}")
    # Repeat the driver's freshness checks on new files, never in the archive.
    return translate(temp, controls and family in ("mini", "history", "dynamic", "refarray"),
                     flags, nested)


def sources(c, record):
    answer, = c.spec()["allowed"]
    f = c.family
    if f in ("history", "mini"):
        older = f == "mini"
        _, spec = history.variant(c, False, original=True)
        same(record["spec"], spec, "history oracle")
        return dict(Caller=history.recovering(answer) if older else history.caller(answer),
                    Audit=history.recovery_audit(spec) if older else history.audit(spec),
                    Link=history.link(answer, older), Witness=history.witness(answer, record))
    if f in ("dynamic", "refarray"):
        name = "DynamicArguments" if f == "dynamic" else "BorrowArguments"
        return dict(Arguments=(ROOT / f"fuzz/{name}.lean").read_text(), **arrays.modules(c))
    if f in ("unique", "list"):
        nodes = f == "list"
        return dict(Open=owner.open_claim(answer, None, nodes),
                    Link=owner.linkage(answer, None, nodes),
                    Witness=owner.record_proof(c.library(), answer),
                    Checks=owner.audit(c.library(), answer, None))
    if f == "ring":
        linked, witness, audit = ring.sources(answer, c.spec()["rejecting_fifo"], False, False)
        client = ring.client(answer)
    else:
        linked, witness, audit = queue.sources(answer, False)
        client = queue.client(answer)
    return dict(Use=client, Linked=linked, Witness=witness, Audit=audit)


def check_lean(folder, c, record, text):
    audited = 0
    for name, expected in text.items():
        if c.family in ("unique", "list"):
            require(0 < record["times"][name] <= 240, f"timing for {name}")
            log = (folder / f"{name}.log").read_text()
            require(not any(x in log for x in ("error:", "warning:")), f"{name} diagnostics")
            require((folder / f"{name}.olean").read_bytes().startswith(b"olean"), "missing object")
            same((folder / f"{name}.lean").read_text(), expected, f"Lean input {name}")
        else:
            log = successful_lean(folder, name, expected, record["commands"][name])
        if "#print axioms " in expected:
            count = check_axioms(expected, log, "Campaign")
            same(count, len(re.findall(r"^#print axioms ", expected, re.M)), "audit arity")
            audited += count
    require(audited >= 4, "missing audits")
    return audited


def negative(folder, name, claim, command, reason, goal, mini):
    """Check the generated claim and its specific failure. Never execute the saved command."""
    path = folder / f"{name}.lean"
    require(not path.is_symlink() and path.read_bytes() == claim.encode(), f"{name}: changed claim")
    same(command["cmd"], ["lean", "-j1", "-R", ".", "-o", f"{name}.olean", path.name],
         f"{name}: recipe")
    same(command["status"], 1, f"{name}: status")
    wall = command["wall_s"]
    require(type(wall) in (float, int) and 0 < wall <= 240, f"{name}: invalid timing")
    same(command["stderr"], "", f"{name}: stderr")
    lines = command["stdout"].splitlines()
    token = "rfl" if mini else "by cpp_client"
    (line, col), = [(i, s.index(token)) for i, s in enumerate(claim.splitlines(), 1) if token in s]
    message = "Tactic `rfl` failed: The left-hand side" if mini else "unsolved goals"
    same(lines[0], f"{path.name}:{line}:{col}: error: {message}", f"{name}: diagnostic")
    require(not any(re.search(r"\b(?:error|warning)[:(]", s) for s in lines[1:]),
            f"{name}: extra diagnostic")
    same([s for s in lines if s.startswith("case ")], [reason], f"{name}: failure reason")
    same([s for s in lines if s.startswith("⊢")], [goal], f"{name}: residual goal")


def control_count(folder, c, saved, controls):
    """Count the probes the driver reports, independently of the saved total."""
    f = c.family
    if f in ("queue", "ring", "unique", "list"):
        same(saved.get("controls", []), [], "unexpected negative probes")
        # Only Queue and Ring include an audited wrong-result refutation.
        return int(f in ("queue", "ring"))
    if f in ("dynamic", "refarray"):
        names = list(c.library().controls())
        same(saved.get("controls"), names, "array negative probes")
        return len(names)
    require(f in ("history", "mini"), "unknown probe policy")
    tests = {}
    if controls:
        answer, = c.spec()["allowed"]
        if f == "mini":
            tests["Wrong"] = (history.recovering(answer + 1), "case answer",
                              f"⊢ (Framework.checked (inspect program) ⋯).args.answer = {answer + 1}")
        else:
            (line, col), = [(i, s.index("v.capacity()") + 1) for i, s in
                            enumerate(c.render("source").splitlines(), 1) if "return v.capacity();" in s]
            site = f"case.cpp:{line}:{col}"
            tests["Wrong"] = (history.caller(answer + 1), f"case answer.«{site}»",
                              "⊢ Framework.Companion.Interface.answer "
                              f"(Framework.checked (Framework.Companion.read Caller.Spec program) ⋯) = {answer + 1}")
            goal = f"⊢ VerifiedMain program (fun x => x = {answer}) fun x => False"
            tests["Missing"] = (history.caller(answer, 0), f"case «{site} missing compatible companion»", goal)
            tests["Ambiguous"] = (history.caller(answer, 2), f"case «{site} ambiguous contracts»", goal)
    names = ["stale_source", "edited_id", "stale_header", *tests] if controls else []
    same(saved.get("controls"), names, "negative probes")
    same(sorted(saved["commands"]), sorted(["Program", "Caller", "Audit", "Link", "Witness", *tests]),
         "history probe commands")
    for name, (claim, reason, goal) in tests.items():
        negative(folder, name, claim, saved["commands"][name], reason, goal, f == "mini")
    return len(names)


def evidence(folder, work, c, key, controls):
    f = c.family
    selected = read(folder / "selection.json")
    for k, v in driver.inputs(c, key).items():
        same(selected[k], v, k)
    same(selected["artifacts"], driver.artifacts(folder), "saved artifacts")
    same(selected["stage"], "pass", "result")
    same(selected["commands"]["replay"]["status"], 0, "kernel check")
    paired = f in ("mini", "history")
    saved = read(folder / ("record.json" if paired else "result.json"))
    same(saved["case"], selected["case"], "proof input")
    same(saved["stage"], "complete" if paired or f in ("unique", "list") else "pass", "proof")
    if not paired:
        same(saved["spec"], c.spec(), "oracle")
    coalesced = paired or f in ("refarray", "ring")
    observations(saved, c.spec()["allowed"],
                 nodes=500000 if coalesced else 100000000 if f == "list" else 10000000,
                 fuel=10000 if paired else 5000 if f == "ring" else 2000, coalesced=coalesced)
    for k in ("native", "search", "nodes", "coalesced", "fuel"):
        same(selected[k], saved[k], k)
    program = translation(work, folder, c, controls)
    same(saved.get("program_sha256", saved.get("program")), digest(program), "translation digest")
    text = dict(Program=program, **sources(c, saved))
    same(selected["roots"], sorted(text), "checked roots")
    replay = selected["commands"]["replay"]
    same(replay["cmd"], ["lake", "env", "leanchecker", *sorted(text)], "replay recipe")
    audited = check_lean(folder, c, saved, text)
    automatic = f not in ("mini", "refarray", "dynamic")
    same(selected["automatic_client"], automatic, "client class")
    if automatic:
        script = text.get("Use", text.get("Caller", text.get("Open")))
        if paired:
            script = script.replace("set_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n", "")
        name = "client" if "Open" in text else "caller"
        require(explicit_invocation(script, name, "client"), "not an automatic caller")
    return dict(family=f, point=key, automatic_client=automatic, audited=audited,
                wall_s=selected["wall_s"], source_sha256=selected["source"],
                spec_sha256=selected["spec"], structure_sha256=selected["structure"],
                controls=control_count(folder, c, saved, controls))


def validate(directory):
    root = Path(directory).resolve()
    where = root
    try:
        summary = read(root / "summary.json")
        versions(root)
        with TemporaryDirectory() as temp:
            work = Path(temp)
            with regenerate(work, summary["settings"], summary["selection"]["direct"]):
                cases = plan(summary)
                names = [f"{i:03d}-{c.family}" for i, (c, _, _) in enumerate(cases)]
                same(summary["passed"], names, "positive denominator")
                same(summary["failed"], [], "failures")
                found = [p.name for p in root.iterdir() if p.is_dir() and p.name != "regressions"]
                same(sorted(found), sorted(names), "case folders")
                rows = []
                for i, (c, key, kind) in enumerate(cases):
                    where = root / names[i]
                    require(not where.is_symlink(), "linked proof directory")
                    row = evidence(where, work / names[i], c, key, i == 0 or key.endswith(":0"))
                    rows.append(dict(row, origin=kind))
        families = Counter(row["family"] for row in rows)
        complete = summary["selection"]["frozen"] and families == {
            f: DENOMINATORS[f] for f in driver.FAMILIES}
        return dict(complete_frozen=complete, planned=len(cases), passed=len(rows), families=dict(families),
                    automatic_clients=sum(row["automatic_client"] for row in rows),
                    automatic_bodies=0, audited=sum(r["audited"] for r in rows),
                    controls=sum(r["controls"] for r in rows), native=4*len(rows),
                    complete_searches=len(rows), records=rows)
    except (OSError, TypeError, AttributeError, LookupError, ValueError, subprocess.SubprocessError) as err:
        raise ValueError(f"{where}: {err}") from err


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--complete", action="store_true")
    args = cli.parse_args()
    result = validate(args.directory)
    require(not args.complete or result["complete_frozen"], "incomplete selection")
    print(json.dumps(result, sort_keys=True, indent=2))
