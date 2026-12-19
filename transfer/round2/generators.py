"""Opt-in generator checks and direct replay for the pinned second transfer selection."""
from argparse import ArgumentParser
import json
import subprocess

from streams import Draw, FAMILIES, HERE, LIMITS, ROOT, SEED, render, select, streams
from inputs import check, pattern, predictions, read


def prepare():
    subprocess.run(["cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example",
                    "transfer2"], cwd=ROOT, check=True)


def variants(family, case):
    candidates = streams(family, "shrink", *case)
    for smaller in candidates:
        smaller.validate(family)
        check(sum(smaller) < sum(case) and smaller[:3] == case[:3], "changed feature during shrinking")
        check(pattern(render(family, smaller)) == pattern(render(family, case)), "changed control structure")
    return candidates


def replay(family, index):
    point = f"{SEED}:{index}"
    item, = [row for row in read(HERE/"draws.json") if (row["family"], row["point"]) == (family, point)]
    case, = streams(family, "draw", TESTS=0, REPLAY=point)
    check(list(case) == item["draw"], "changed replay")
    case.validate(family)
    return case


def verify():
    frozen = read(HERE / "draws.json")
    check(select() == frozen, "changed stream selection")
    report = {}
    for family in FAMILIES:
        streams(family, "check")
        samples = [replay(family, i) for i in range(6)]
        samples.extend([Draw(0, 0, 0, 0, 0), Draw(*LIMITS[family])])
        sources = [render(family, sample) for sample in samples]
        outcomes = [predictions.generated(family, sample) for sample in samples]
        forms = {pattern(src) for src in sources}
        for result in outcomes:
            check(len(result["allowed"]) == 1 and 0 <= result["allowed"][0] < 239, "oracle range")
        count = sum(len(variants(family, sample)) for sample in samples)
        check(count > 0 and len(forms) >= 2 and len({r["allowed"][0] for r in outcomes}) >= 2,
              "missing feature, result or shrink variation")
        report[family] = dict(replayed=6, boundaries=2, sources=len(set(sources)), shapes=len(forms),
                              candidates=count)
    return report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, metavar=("FAMILY", "INDEX"))
    args = parser.parse_args()
    prepare()
    if args.replay:
        family, i = args.replay
        case = replay(family, int(i))
        print(render(family, case), end="")
        print(json.dumps(predictions.generated(family, case), sort_keys=True))
    else:
        print(json.dumps(verify(), sort_keys=True))
