"""Price the scalar replay add-on, separating declarations and emitted scripts."""
import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discovery import ROOT, SRC, EMIT, charge, checked, read, require, total

HERE = SRC / "strong"
TOOLS = ("Loop", "Call", "Steps", "Render", "Discover")
PROVIDERS = ("Count", "Lower", "Below", "After", "Length", "Different", "Gap", "Classify", "Reload")


def module(name):
    return read(HERE / f"Strong{name}.lean").decode().splitlines()


def application(out, name):
    lines = module(name)
    start, = [i for i, line in enumerate(lines) if line.startswith("cpp_discover_scalar ")]
    stop = lines.index("#print axioms correct")
    require(stop == start + 3 and not any(" by" in v for v in lines[start:stop]), name)
    stream = read(out / f"Strong{name}.log").decode()
    rows = stream.splitlines()
    verdict = f"'Direct.{name}.correct' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(rows[-1] == verdict and all(s not in stream for s in ("PANIC", "sorryAx", "error:")),
            "invalid proof output " + name)
    search, = re.findall(r"(\d+) directions, (\d+) rows, (\d+) abstract edges", stream)
    rank, = [s.strip() for s in rows if s.strip().startswith(("natural rank ", "lexicographic rank "))]
    attempts, = re.findall(r"^\[Theseus.discovery.search\] scalar replay (\d+/\d+)", stream, re.M)
    require(attempts.startswith("1/") and "scalar rejected" not in stream, "unexpected replay " + name)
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
    data = {}
    for fragment, head in zip(parts, ("def layout", "def inferred", "set_option"), strict=True):
        require(fragment[0].startswith(head), "misordered command " + name)
        data[head] = charge(fragment)
    require("theorem correct : spec := by" in stream, "missing proof")
    return dict(source=charge(lines), command=charge(lines[start:stop]), emitted=total(data.values()),
                fragments=data, directions=int(search[0]), candidates=int(search[1]), edges=int(search[2]),
                replay=attempts, rank=rank)


def report(out):
    checked(HERE / "sources.sha256")
    shared = checked(SRC / "inference.sha256")
    for manifest in (HERE / "sources.sha256", SRC / "inference.sha256"):
        require(read(out / manifest.name) == read(manifest), "different inventory")
    apps = {k: application(out, k) for k in PROVIDERS}
    support = {k: charge(module(k)) for k in TOOLS}
    return dict(shared=total(charge(read(ROOT / p).decode().splitlines()) for p in shared),
                added=total(support.values()), audit=charge(module("Audit")), modules=support,
                totals={k: total(a[k] for a in apps.values()) for k in ("command", "emitted", "source")},
                applications=apps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    print(json.dumps(report(parser.parse_args().out), indent=2, sort_keys=True))
