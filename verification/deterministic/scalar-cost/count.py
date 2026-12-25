"""Direct source spans and emitted script fragments for the public scalar examples.

Lines are physical. Active lines and lexical tokens follow the project meter.
The manual partitions cover every active line. The two tactic hints within
each script and each selection and specification within a command are subsets.
Whole-file views overlap. Only the original pair has a manual comparator.
Traces cover emit calls for layout, annotation and proof, omitting selected,
allowed, objective and spec. Missing output stays unmeasured. This inventory
cannot establish proof validity, transitive costs, timing or compiled size.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from framework_measure import WORD, strip_comments

MANUAL = {
    "CountEqual": {
        "setup": [(1, 2), (4, 5), (63, 63)], "selection": [(7, 7)], "layout": [(9, 10)],
        "requires": [(12, 12)], "contract": [(14, 16)], "invariant": [(18, 22)],
        "advanceCount": [(24, 28)], "options": [(30, 31)], "claim": [(33, 33)],
        "script": [(34, 60)], "axioms": [(62, 62)]},
    "LowerBound": {
        "setup": [(1, 2), (4, 5), (97, 97)], "answer": [(8, 9)], "partition": [(11, 29)],
        "selection": [(31, 31)], "layout": [(33, 34)], "requires": [(36, 37)],
        "contract": [(39, 41)], "state": [(43, 46)], "invariant": [(48, 52)],
        "half": [(54, 62)], "options": [(64, 65)], "claim": [(67, 67)],
        "script": [(68, 94)], "axioms": [(96, 96)]},
}
GUIDANCE = {"CountEqual": (41, 52), "LowerBound": (75, 88)}
AUTO = {"Automatic": ["Count", "Lower"], "OtherLoops": ["Below", "After", "Length"],
        "ThreePaths": ["Different"]}
BASE = ["ScalarBind", "RangeCall", "RangeMode", "ScalarOrders", "ScalarRead", "ScalarCall"]
EXTRA = ["LoopSyntax", "ScalarFlow", "ScalarLaws", "ScalarInfer"]
PATHS = {**{n: "tests/framework/scalar/" + n + ".lean" for n in MANUAL},
         **{n: "tests/framework/scalar-auto/" + n + ".lean" for n in AUTO},
         **{n: "Theseus/Framework/" + n + ".lean" for n in BASE + EXTRA}}
PINS = {
    "CountEqual": "c2f09a4a663eaa6bf0fc2c9a546f2799d7c09fb212b69d525568ebca16660e09",
    "LowerBound": "fa372e0e473365f38866b6d7942b8cac2a382973e790adc9c3a31fa5869f19cf",
    "Automatic": "9fffe1ba2c386222c07955a59b71d30ab785abfee9487aa9455733145350c2af",
    "OtherLoops": "f989c0508c982478cf00f5ab6722e525b8e2e51bbdb0f9eef785745a289b6e07",
    "ThreePaths": "8aad1ee37baf95f74ef8cb04578c2c59daa991774abec238433821ad7ca47adb",
    "ScalarBind": "41557c3f15754b27cdd9146fc8f665e6293d7ca62a06395174e8885f485f823a",
    "RangeCall": "07be47fab4cc09bf5bf2814e2f044ab05c49c2859c73f12ff9df7a4e928262ac",
    "RangeMode": "d5f4bd1693440d8ded5f1bf8d6424cc4df7718c1ed14070e94e536ae2b697dbf",
    "ScalarOrders": "8bc4a4ead836a17a589ed7e8b76336e542e2556bea87cffa8bbf268b569a6571",
    "ScalarRead": "60cd3c2d00b43f743d647804a274d0e4ab95ffeb1ca3480055cfb32068ed3779",
    "ScalarCall": "710415368e921a4e775c658134acc51ad114b312e2d95e73c72ac93ac678cb50",
    "LoopSyntax": "7f65413d66d4a4110a408d8ca9a454605679853905f8dc2b6d25f6b751489045",
    "ScalarFlow": "b69efac10d3cb0b89511f717d5123bda5b5098675cb3f9106c4b4495f999c245",
    "ScalarLaws": "f5887aa449cd05ef3937f92f85ccc8d29d08e4f75fabdb0db3e51c59154ae04e",
    "ScalarInfer": "f66c96d4433464c77d7dbe7c07122c9ff6d75fc0a019de6d0345774fe6d1a7cc",
}
TRACES = {"Automatic": "21b25565a85be9bf841d520f1839f7b283408efa9c71732dba1a29b968003c9e",
          "OtherLoops": "8e8eca58d5ce41726f04306621c83addb5f70db39e025d05677011b31f2049b9",
          "ThreePaths": "e8f339e1063692a273462d5e1ff7c9b8a503e042ad5c4eb59868395c1bebfdee"}
MARK = "[Theseus.scalar.infer] "


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read(path):
    limit = 1 << 20
    require(path.is_file() and not path.is_symlink(), "invalid file " + path.name)
    with path.open("rb") as f:
        data = f.read(limit + 1)
    require(0 < len(data) <= limit, "invalid size " + path.name)
    return data


def pinned(data, digest, name):
    require(sha256(data).hexdigest() == digest, "changed input " + name)
    return data.decode().splitlines()


def counts(lines):
    tokens = [len(WORD.findall(s)) for s in lines]
    return dict(lines=len(tokens), active=sum(n > 0 for n in tokens), tokens=sum(tokens))


def total(rows):
    rows = list(rows)
    return {k: sum(x[k] for x in rows) for k in ("lines", "active", "tokens")}


def partition(lines, spans):
    seen, rows = set(), {}
    for key, pairs in spans.items():
        part = []
        for start, end in pairs:
            require(1 <= start <= end <= len(lines), "invalid span " + key)
            for i in range(start, end + 1):
                require(i not in seen and lines[i-1].strip(), "overlap or inactive line " + key)
                seen.add(i)
                part.append(lines[i-1])
        rows[key] = dict(spans=pairs, **counts(part))
    whole = counts(lines)
    require(len(seen) == whole["active"] and total(rows.values())["tokens"] == whole["tokens"],
            "uncovered input")
    return rows


def source(name, data):
    lines = pinned(data, PINS[name], name)
    code = strip_comments(data.decode(), ".lean").splitlines()
    require(len(code) == len(lines), "line drift")
    result = dict(path=PATHS[name], sha256=PINS[name], whole=counts(code))
    if name in MANUAL:
        result["parts"] = partition(code, MANUAL[name])
        loop, branch = GUIDANCE[name]
        start, end = MANUAL[name]["script"][0]
        require(start <= loop < branch <= end and "cpp_scalar_loop " in code[loop-1]
                and "cpp_scalar_if " in code[branch-1], "guidance locations")
        result["withinScript"] = dict(linesAt=[loop, branch], **counts([code[loop-1], code[branch-1]]))
    elif name in AUTO:
        parts = {"setup": [(1, 2), (4, 4)], "axioms": []}
        commands = {}
        for i, label in enumerate(AUTO[name]):
            first = 7 + 7 * i
            require(lines[first-2] == "namespace Demo.Auto." + label and
                    lines[first-1].startswith("cpp_readonly ") and lines[first].startswith("  requires ") and
                    lines[first+1].startswith("  ensures ") and lines[first+2] == "#print axioms correct" and
                    lines[first+3] == "end Demo.Auto." + label, "command scope")
            parts["setup"].extend([(first-1, first-1), (first+4, first+4)])
            parts["axioms"].append((first+3, first+3))
            parts[label] = [(first, first+2)]
            commands[label] = {key: counts([code[first-1+j]]) for j, key in
                               enumerate(["selection", "requires", "ensures"])}
        result["parts"] = partition(code, parts)
        result["withinCommands"] = commands
    return result


def generated(name, data):
    lines = pinned(data, TRACES[name], name)
    cases, offset = {}, 0
    for case in AUTO[name]:
        ack = f"'Demo.Auto.{case}.correct' depends on axioms: [propext, Classical.choice, Quot.sound]"
        end = lines.index(ack, offset)
        fragment = lines[offset:end]
        require([i for i, v in enumerate(fragment) if v.startswith(MARK)] == [0, 1, 6], "trace boundaries")
        code = strip_comments("\n".join(s.removeprefix(MARK) for s in fragment), ".lean").splitlines()
        require(code[0].startswith("def layout :") and code[1].startswith("def inferred ") and
                code[6] == "set_option maxRecDepth 8192 in" and
                code[7].strip() == "set_option maxHeartbeats 4000000 in" and
                code[8].strip() == "theorem correct : spec := by" and
                code[9].strip() == "cpp_scalar_enter selected", "generated declarations")
        parts = partition(code, {"layout": [(1, 1)], "invariant": [(2, 6)], "options": [(7, 8)],
                                 "claim": [(9, 9)], "script": [(10, len(code))]})
        cases[case] = dict(traceLines=[offset+1, end], parts=parts, emitted=counts(code))
        offset = end + 1
    require(offset == len(lines), "extra output")
    return dict(sha256=TRACES[name], cases=cases, emitted=total(v["emitted"] for v in cases.values()))


def report(traces):
    require(traces.keys() == TRACES.keys(), "wrong trace set")
    files = {name: source(name, read(ROOT / path)) for name, path in PATHS.items()}
    groups = {"manualPair": list(MANUAL), "inferredPair": ["Automatic"], "additional": ["OtherLoops", "ThreePaths"],
              "sharedBase": BASE, "inference": EXTRA, "manualPairWithSupport": [*MANUAL, *BASE],
              "inferredPairWithSupport": ["Automatic", *BASE, *EXTRA]}
    views = {key: dict(modules=names, whole=total(files[n]["whole"] for n in names))
             for key, names in groups.items()}
    for key in ("inferredPair", "additional"):
        views[key]["commands"] = total(files[n]["parts"][case] for n in groups[key] for case in AUTO[n])
    return dict(schema="theseus.scalar.source/1", files=files, overlappingViews=views,
                traceOmits=["selected", "allowed", "objective", "spec"],
                generated={n: generated(n, read(p)) for n, p in traces.items()})


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("automatic", type=Path)
    p.add_argument("other_loops", type=Path)
    p.add_argument("three_paths", type=Path)
    p.add_argument("--check", type=Path)
    args = p.parse_args()
    result = report(dict(Automatic=args.automatic, OtherLoops=args.other_loops, ThreePaths=args.three_paths))
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.check:
        require(read(args.check) == raw, "report drift")
    else:
        sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"Scalar source review failed: {exc}")
