"""Count the declared inputs and the emitted Lean text of the six mutable loops."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from count import ROOT, counts, partition, pinned, read, require, strip_comments, total

EXAMPLES = ROOT / "tests/framework/mutable"
LOCK = "f00b8db262516f7cb115ef3a2c6d4219a504a3b293ead853228964ae20ec90a1"
TRACE = "[Theseus.mutable.infer] "


def inventory(output):
    labels = ["inference", "imports", "commands", "emitted"]
    locks = [read(EXAMPLES / (name + ".sha256")) for name in labels]
    require(sha256(b"".join(locks)).hexdigest() == LOCK, "changed source or trace inventory")
    rows = {}
    for name, lock, base in zip(labels, locks, [ROOT, EXAMPLES, EXAMPLES, output], strict=True):
        rows[name] = {}
        for row in lock.decode().splitlines():
            digest, path = row.split("  ")
            rows[name][Path(path).stem] = pinned(read(base / path), digest, path)
    return rows


def lean(lines):
    return strip_comments("\n".join(lines) + "\n", ".lean").splitlines()


def charge(raw, log):
    code = lean(raw)
    ns, = [line.split()[1] for line in code if line.startswith("namespace ")]
    first, = [i for i, line in enumerate(code, 1) if line.startswith("cpp_mutable ")]
    last, = [i - 1 for i, line in enumerate(code, 1) if line.startswith("#print axioms ")]
    args = code[first - 1:last]
    stages = ["cpp_mutable", "requires", "modifies", "ensures", "invariant", "decreases"]
    starts = []
    for name in stages:
        pos, = [i for i, line in enumerate(args, 1) if line.lstrip().startswith(name + " ")]
        starts.append(pos)
    parts = partition(args, {name: [(start, stop - 1)]
        for name, start, stop in zip(stages, starts, starts[1:] + [len(args) + 1], strict=True)})
    require(log[-1] == f"'{ns}.correct' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "unexpected proof report")
    require([i for i, line in enumerate(log) if line.startswith(TRACE)] == [0, 1, 7], "trace markers")
    emitted = lean([line.removeprefix(TRACE) for line in log[:-1]])
    require(emitted[0].startswith("def layout :") and emitted[1].startswith("def inferred ") and
            emitted[9].strip() == "theorem correct : spec := by", "generated declarations")
    sections = partition(emitted, {"layout": [(1, 1)], "loop": [(2, 7)], "options": [(8, 9)],
                                   "claim": [(10, 10)], "proof": [(11, len(emitted))]})
    return dict(file=counts(code), command=counts(args), inputs=parts,
                emitted=counts(emitted), fragments=sections)


def report(output):
    files = inventory(output)
    apps = {name: charge(lines, files["emitted"][name]) for name, lines in files["commands"].items()}
    modules = {name: counts(lean(lines)) for name, lines in files["inference"].items()}
    totals = {kind: total(row[kind] for row in apps.values()) for kind in ("file", "command", "emitted")}
    for prefix in ("Mutable", "Scalar", "Range", "LoopSyntax"):
        totals[prefix] = total(row for name, row in modules.items() if name.startswith(prefix))
    require(total(totals[p] for p in ("Mutable", "Scalar", "Range", "LoopSyntax")) == total(modules.values()),
            "unclassified shared module")
    return dict(modules=modules, apps=apps, totals=totals,
                importedLines={name: len(lines) for name, lines in files["imports"].items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    data = (json.dumps(report(args.output), indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        require(read(args.check) == data, "report drift")
    else:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"Mutable source review failed: {exc}")
