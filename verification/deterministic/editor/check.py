#!/usr/bin/env python3
"""Check editor observations as data and exercise stale-packet controls without starting Lean."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from snapshots import (PROOFS, PARENTS, PLANS, ROOT, encode, literal, original, pair,
                       probe, require, source, text)


def read(path):
    require(path.is_file() and path.stat().st_size <= 2**23, "oversize report")
    raw = path.read_bytes()
    result = json.loads(raw)
    require(encode(result) == raw, "noncanonical report")
    return result


def applied(data, edits):
    lines = data.splitlines(True)
    limit = len(lines)
    require(0 < len(edits) <= 4096, "invalid number of edits")
    for item in edits:
        a, b = (item["range"][key] for key in ("start", "end"))
        i, j = a["line"], b["line"]
        require(a["character"] == b["character"] == 0 and 0 <= i <= j <= limit,
                "invalid or overlapping ranges")
        lines[i:j] = [item["text"]]
        limit = i
    return "".join(lines)


def status(meta):
    require(meta["freshAcceptance"] is False and meta["savings"] is None, "editor credit")


def validate(snap, side, name, version, work, versions):
    uri = (work / (name + ".lean")).as_uri()
    src = versions[version-1]
    expected = dict(uri=uri, version=version)
    require(snap["wait"] == expected and snap["reply"] == {}, "incorrect barrier")
    require(snap["connected"] is (version == 1), "reconnected worker")
    require(snap["textHash"] == hashlib.sha256(src.encode()).hexdigest(), "buffer mismatch")
    if version == 1:
        require(snap["changes"] == [], "unexpected open changes")
    else:
        require(applied(versions[0], snap["changes"]) == src, "changes miss target")
    progress = snap["progress"]
    require(progress and all(p["textDocument"] == expected for p in progress)
            and progress[-1]["processing"] == [], "stale progress")
    pubs = snap["publications"]
    require(pubs, "missing diagnostics")
    for p in pubs:
        require(p["uri"] == uri and p.get("version") == version and not p.get("isIncremental"),
                "stale diagnostics")
        require(all(item["severity"] == 3 for item in p["diagnostics"]), "unexpected diagnostics")
    diags = pubs[-1]["diagnostics"]
    hover, goal = probe(name, version, src)
    require(snap["hover"] == hover and snap["position"] == goal, "different position")
    symbol = snap["symbol"]
    msg = " ".join(symbol["contents"]["value"].split())
    program = "Pair." + (side.lower() if version == 1 else "edit" + side)
    if name.startswith("Generated"):
        require(not diags and f"{program} : Theseus.Program" in msg, "different program")
        require(snap["goals"] is None and snap["interactiveGoalCount"] == 0, "spurious goal")
    else:
        claim = (("Iteration", "body", "edited") if side == "A" else ("Parent", "2", "3"))
        require(PARENTS[side] in msg and f"{claim[0]} a {program} {claim[version]} ∧" in msg
                and msg.count("world a " + program + ")") == 3, "different parent")
        names = [PARENTS[side], "Observers.retained" + side]
        require(len(diags) == len(names), "missing declaration")
        for decl, item in zip(names, diags):
            line = src.splitlines().index("#print axioms " + decl.split(".")[-1])
            require(item["range"] == dict(start=dict(line=line, character=0),
                                          end=dict(line=line, character=6)), "old diagnostic line")
            expected_axioms = f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(item["message"] == expected_axioms, "incorrect axiom list")
        goals = snap["goals"]["goals"]
        require(len(goals) == snap["interactiveGoalCount"] == int(side == "B"), "goal mismatch")
        if goals:
            assignment = ('"31:5" "31:11"', '"32:5" "32:11"')[version-1]
            require(f"Segment {program}" in goals[0] and f"Replace.assignment {assignment}" in goals[0]
                    and f"(some (j, n))) {claim[version]}))" in goals[0], "different live goal")
    for key in ("waitedNs", "queryNs"):
        require(type(snap[key]) is int and 0 < snap[key] < 240 * 10**9, "invalid duration")


def rejected(test, expected):
    try:
        test()
    except ValueError as exc:
        if str(exc) == expected:
            return
        raise
    raise ValueError("accepted invalid report for " + expected)


def controls(before, current, args):
    cases = {
        "stale diagnostics": lambda s: s["publications"].append(before["publications"][-1]),
        "missing diagnostics": lambda s: s.update(publications=[]),
        "old diagnostic line": lambda s: s["publications"][-1].update(
            diagnostics=before["publications"][-1]["diagnostics"]),
        "stale progress": lambda s: s.update(progress=before["progress"]),
        "different parent": lambda s: s.update(symbol=before["symbol"]),
        "incorrect barrier": lambda s: s.update(wait=before["wait"]),
        "unexpected diagnostics": lambda s: s["publications"][-1]["diagnostics"][0].update(severity=1),
        "missing declaration": lambda s: s["publications"][-1]["diagnostics"].pop(),
        "reconnected worker": lambda s: s.update(connected=True),
        "changes miss target": lambda s: s["changes"].pop(),
    }
    for error, mutate in cases.items():
        snap = copy.deepcopy(current)
        mutate(snap)
        rejected(lambda: validate(snap, *args), error)
    return list(cases)


def check(fresh, out):
    meta = read(out / "session.json")
    status(meta)
    rejected(lambda: status(dict(meta, freshAcceptance=True)), "editor credit")
    book = literal(fresh / "envelope.json")
    require(pair.digest(fresh / "envelope.json") == meta["envelope"], "wrong input release")
    require(meta["lean"] == book["environment"]["versions"]["lean"] and
            meta["server"]["serverInfo"]["name"] == "Lean 4 Server" and
            meta["command"][1:] == ["--server", "-j1"], "different server")
    for script in ("lsp.py", "snapshots.py"):
        require(meta["scripts"][script] == pair.digest(HERE / script), "collector drift")
    for name, digest in meta["objects"].items():
        require(name.isidentifier() and pair.digest(out / "deps" / (name + ".olean")) == digest,
                "local dependency drift")
    report = dict(freshAcceptance=False, savings=None, verifiedEditorOnly=True, snapshots={},
                  controls={"session": ["editor credit"]})
    for side, proof in PROOFS.items():
        receipt = text(out / "work" / PLANS[side])
        require(receipt == book["plans"][side], "receipt mismatch")
        for name in ("Generated" + side, "Receipt" + proof):
            versions = [text(out / "versions" / f"{name}-{i}.lean") for i in (1, 2)]
            if name.startswith("Generated"):
                expected = [book["native"][s]["code"] for s in (side, "Edit" + side)]
            else:
                now = text(source(name))
                require(now == book["proof"]["sources"][str(source(name).relative_to(ROOT))],
                        "changed receipt parent")
                expected = [original(side, now, text(source("Reuse" + proof))), now]
            require(versions == expected and text(out / "work" / (name + ".lean")) == versions[0],
                    "version drift")
            before, current = (read(out / f"{name}-{i}.json") for i in (1, 2))
            for n, snap in enumerate((before, current), 1):
                args = (side, name, n, out / "work", versions)
                validate(snap, *args)
                report["snapshots"][f"{name}-{n}"] = {
                    k: snap[k] for k in ("textHash", "waitedNs", "queryNs")}
            if name.startswith("Receipt"):
                report["controls"][side] = controls(before, current, args)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh", type=Path)
    parser.add_argument("out", type=Path)
    opts = parser.parse_args()
    sys.stdout.buffer.write(encode(check(opts.fresh.resolve(), opts.out.resolve())))
