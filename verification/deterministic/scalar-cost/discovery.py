"""Describe the discovery panel from pinned source and individual Lean streams.

Use a completed verify.sh directory. This is a source meter, not proof checking.
The three emitted fragments exclude selections and syntax-level contract
definitions. The final table measures selected successful scripts separately
from search attempts and timing. Do not count incomplete scripts as proofs.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from count import ROOT, counts, read, require, strip_comments, total

SRC = ROOT / "tests/framework/discovery"
LABEL = "[Theseus.discovery."
EMIT = LABEL + "emit] "
STAGES = ("Exploration", "Strength", "Observe", "Cut", "Signed")
FIRST = {f"Positive{i}" for i in range(1, 8)}
SECOND = {f"TrialPositive{i}" for i in range(1, 9)}
THIRD = {f"FinalPositive{i}" for i in range(1, 7)}


def checked(file):
    rows = {}
    for line in read(file).decode().splitlines():
        digest, name = line.split("  ")
        require(name not in rows and sha256(read(ROOT / name)).hexdigest() == digest, "changed " + name)
        rows[name] = digest
    return rows


def charge(lines):
    code = strip_comments("\n".join(lines) + "\n", ".lean").splitlines()
    return counts(code)


def declarations(file):
    lines = read(file).decode().splitlines()
    parts = {}
    for index, line in enumerate(lines):
        if line.startswith("cpp_discover "):
            k = line.split('"')[1]
            end = lines.index("#print axioms correct", index)
            require(k not in parts, "duplicate key")
            parts[k] = charge(lines[index:end])
    return parts


def stages(stream):
    return [dict(stage=kind, ms=int(ms), heartbeats=int(hb)) for kind, ms, hb in
            re.findall(r"^\[Theseus.discovery.time\] (.+) (\d+) ms (\d+) heartbeats$", stream, re.M)]


def selected(key, source, stream):
    require("PANIC" not in stream and "sorryAx" not in stream, "invalid proof log " + key)
    lines = stream.splitlines()
    summary = re.findall(r"(\d+) directions, (\d+) rows, (\d+) abstract edges", stream)
    fragments = []
    for i, line in enumerate(lines):
        if line.startswith(EMIT):
            chunk = [line.removeprefix(EMIT)]
            for more in lines[i + 1:]:
                if not more.startswith(" "):
                    break
                chunk.append(more)
            fragments.append(chunk)
    require(len(summary) == 1 and len(fragments) == 3 and
            all(f[0].startswith(s) for f, s in zip(fragments, ("def layout", "def inferred", "set_option"),
                                                   strict=True)), "fragment count " + key)
    require("theorem correct : spec := by" in stream, "missing proof " + key)
    times = stages(stream)
    require(len(times) >= 3 and times[-1]["stage"].startswith("replay "), "missing timing")
    rank, = [v.strip() for v in lines if v.strip().startswith(("natural rank ", "lexicographic rank "))]
    return dict(key=key, source=source, emitted=total(charge(f) for f in fragments), times=times,
                directions=int(summary[0][0]), rows=int(summary[0][1]), edges=int(summary[0][2]),
                rank=rank, fragments=sha256("\n".join(v for f in fragments for v in f).encode()).hexdigest())


def cases(output, folder, prefix, answers, count):
    entries = json.loads(read(SRC / folder / "intent.json"))["cases"]
    transfer = []
    for case in entries:
        stem = prefix + Path(case["file"]).stem
        cmd = read(SRC / folder / case["file"]).decode()
        require(cmd.startswith('cpp_discover program "' + case["key"] + '"'), "target changed")
        require((case["expected"] == "positive") == stem.startswith(prefix + "Positive"),
                "unexpected intent " + stem)
        src = charge(cmd.splitlines())
        stream = read(output / (stem + ".log")).decode()
        rc = int(read(output / (stem + ".status")))
        passed = stem in answers
        require(rc == int(not passed), "unexpected status for " + stem)
        row = selected(case["key"], src, stream) if passed else dict(
            key=case["key"], source=src, times=stages(stream))
        row.update(expected=case["expected"], proved=passed, case=stem)
        transfer.append(row)
    require(len(transfer) == count == len({r["case"] for r in transfer}) and
            {r["case"] for r in transfer if r["proved"]} == answers, "incomplete inventory " + folder)
    return transfer


def report(output):
    engine = SRC / "inference.sha256"
    require(read(output / engine.name) == read(engine), "different discovery source inventory")
    shared = checked(engine)
    checked(SRC / "commands.sha256")
    support = {n: charge(read(ROOT / n).decode().splitlines()) for n in shared}
    dev = []
    files = []
    for name in STAGES:
        file = SRC / (name + ".lean")
        files.append(charge(read(file).decode().splitlines()))
        inputs = declarations(file)
        stream = read(output / (name + ".log")).decode()
        require(stream.count("depends on axioms: [propext, Classical.choice, Quot.sound]") == len(inputs), name)
        chunks = stream.split(LABEL + "time] projection ")[1:]
        for (key, row), chunk in zip(inputs.items(), chunks, strict=True):
            dev.append(selected(key, row, LABEL + "time] projection " + chunk))
    require(len(dev) == 13, "incomplete development panel")
    first = cases(output, "first", "", FIRST, 10)
    second = cases(output, "second", "Trial", SECOND, 11)
    third = cases(output, "third", "Final", THIRD, 9)
    return dict(engine=sha256(read(engine)).hexdigest(),
                development=dev, first=first, second=second, third=third, support=support, totals=dict(
        new=total(v for n, v in support.items() if Path(n).stem.startswith("Discover")),
        reused=total(v for n, v in support.items() if not Path(n).stem.startswith("Discover")),
        developmentFiles=total(files), developmentCommands=total(r["source"] for r in dev),
        developmentGenerated=total(r["emitted"] for r in dev),
        firstCommands=total(r["source"] for r in first),
        firstGenerated=total(r["emitted"] for r in first if r["proved"]),
        secondCommands=total(r["source"] for r in second),
        secondGenerated=total(r["emitted"] for r in second if r["proved"]),
        thirdCommands=total(r["source"] for r in third),
        thirdGenerated=total(r["emitted"] for r in third if r["proved"])))


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    print(json.dumps(report(args.output), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
