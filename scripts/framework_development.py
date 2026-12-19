"""Opt-in development replays of the extension selectors. Never use the final seeds here."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import sys

import framework_accept as A
import framework_accept_plan as P


def entries():
    jobs = {}
    for group, rows in P.EXTENSIONS.items():
        for index, row in enumerate(rows):
            jobs[f"{group}.{index}"] = dict(row, seed=84026001 + len(jobs))
    P.require(len(jobs) == 31 and sum(len(d["variants"]) for d in jobs.values()) == 51,
              "changed development selection")
    receipt = [(k, v["script"], v["replay"], v["seed"], v["variants"]) for k, v in jobs.items()]
    P.require(P.hash_text(json.dumps(receipt)) ==
              "8dc008ad9893cf72a235c1027aae5a1236805b2b8c8adf02da532de4885f3d6c",
              "changed development seed assignment")
    return jobs


def batch(root, key, entry, read_only):
    args = dict(path=key, commands=[])
    if read_only:
        args["commands"] = A.read(root / key / "commands.json")
    step = A.Step(root, args, {"current-build": A.HERE / ".lake/build/bin"}, read_only)
    step.src = A.HERE
    base = step.call("lake", "env", "printenv", "LEAN_PATH").read_text().strip()
    P.require(base and "\n" not in base, "invalid import path")
    result = P.extension_batch(step, entry, base)
    P.require(step.index == len(args["commands"]), "extra commands")
    return result


def main():
    jobs = entries()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["run", "read"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", action="append", choices=jobs)
    args = parser.parse_args()
    keys = args.only or list(jobs)
    P.require(len(set(keys)) == len(keys), "repeated selector")
    root = args.output.resolve()
    if args.operation == "run":
        root.mkdir(parents=True)
    else:
        P.require(root.is_dir() and {f.name for f in root.iterdir()} == set(keys), "selector inventory")
    tally, failed, modes = Counter(), [], Counter()
    expected = sum(len(jobs[k]["variants"]) * 2 for k in keys)
    for key in keys:
        entry = jobs[key]
        print(key, *entry["script"], entry["replay"], entry["seed"], flush=True)
        try:
            if args.operation == "run":
                original = batch(root, key, entry, False)
            result = batch(root, key, entry, True)
            if args.operation == "run":
                A.history.same(original, result, f"changed result for {key}")
            P.require(result["cases"] == 2 * len(entry["variants"]), "wrong variant count")
        except (OSError, ValueError, KeyError, IndexError, TypeError) as error:
            print(key, "failed", error, file=sys.stderr, flush=True)
            failed.append(key)
            continue
        tally.update({k: result[k] for k in ("cases", "native", "modules", "reports", "rejected")})
        modes.update(result["observations"])
        print(key, "checked", result, flush=True)
    print(f"{len(keys)-len(failed)}/{len(keys)} selectors, {tally['cases']}/{expected} rows in checked batches")
    print("Checked batches only", dict(tally), dict(modes))
    if failed:
        raise SystemExit("Failed selectors " + " ".join(failed))


if __name__ == "__main__":
    main()
