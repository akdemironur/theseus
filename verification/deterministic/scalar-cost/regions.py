"""Check public region inputs and split command, support and emitted source costs."""
import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discovery import ROOT, SRC, EMIT, charge, checked, read, require, total

HERE = SRC / "regions"
PROVIDERS = ("Flag", "Reverse", "Partition", "Remove", "Fill", "Frame", "Variation")


def source(path):
    return read(path).decode().splitlines()


def application(out, name):
    lines = source(HERE / f"Region{name}.lean")
    start, = [i for i, line in enumerate(lines) if line.startswith("cpp_discover_regions ")]
    stop = lines.index("#print axioms correct")
    declaration = lines[start:stop]
    while declaration and not declaration[-1].strip():
        declaration.pop()
    if name != "Variation":
        explicit = source(SRC.parent / "mutable" / f"{name}.lean")
        lower, = [i for i, line in enumerate(explicit) if line.startswith("  requires ")]
        upper, = [i for i, line in enumerate(explicit) if line.startswith("  invariant ")]
        require(explicit[lower:upper] == declaration[1:], "contract mismatch " + name)
    stream = read(out / f"Region{name}.log").decode()
    ns, = [s.split()[1] for s in lines if s.startswith("namespace ")]
    rows = stream.splitlines()
    verdict = f"'{ns}.correct' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(rows[-1] == verdict and "PANIC" not in stream and "sorryAx" not in stream, name)
    summary, = re.findall(r"(\d+) directions, (\d+) rows, (\d+) abstract edges", stream)
    rank, = [s.strip() for s in rows if s.strip().startswith(("natural rank ", "lexicographic rank "))]
    attempts = re.findall(r"^\[Theseus.discovery.search\] region replay (\d+)/(\d+)", stream, re.M)
    expected = 2 if name == "Remove" else 1
    require([int(i) for i, _ in attempts] == list(range(1, expected + 1)) and
            stream.count("] region rejected ") == expected - 1, "replay " + name)
    parts = []
    for i, line in enumerate(rows):
        if not line.startswith(EMIT):
            continue
        block = [line.removeprefix(EMIT)]
        for continuation in rows[i + 1:]:
            if not continuation.startswith(" "):
                break
            block.append(continuation)
        parts.append(block)
    for fragment, head in zip(parts, ("def layout", "def inferred", "open scoped"), strict=True):
        require(fragment[0].startswith(head), "fragment order " + name)
    require("theorem correct : spec := by" in stream, "missing script " + name)
    return dict(source=charge(lines), command=charge(declaration), emitted=total(map(charge, parts)),
                attempts=attempts, candidates=int(summary[1]), rank=rank, edges=int(summary[2]))


def report(out):
    checked(HERE / "sources.sha256")
    engine = checked(HERE / "engine.sha256")
    shared = checked(SRC / "inference.sha256")
    for f in (HERE / "sources.sha256", HERE / "engine.sha256", SRC / "inference.sha256"):
        require(read(f) == read(out / f.name), "different inputs")
    apps = {n: application(out, n) for n in PROVIDERS}
    return dict(applications=apps, engine=total(charge(source(ROOT / p)) for p in engine),
                shared=total(charge(source(ROOT / p)) for p in shared),
                extra={n: charge(source(HERE / f"Region{n}.lean"))
                       for n in ("Nullable", "Empty", "Checks", "Audit")},
                emptySupport=total(charge(source(ROOT / "Theseus" / "Framework" / f"{n}.lean"))
                                   for n in ("EmptyCall", "EmptyMode")),
                totals={k: total(a[k] for a in apps.values()) for k in ("command", "emitted", "source")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    print(json.dumps(report(parser.parse_args().out), indent=2, sort_keys=True))
