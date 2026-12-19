"""Opt-in check of the frozen generated comparison inputs, before proof search."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fuzz"))
import proof_campaign as campaign

MANIFEST = ROOT / "verification" / "draws.tsv"
BATCHES = ((20261218, 6), (8731209, 6), (20261219, 3))


def digest(data):
    return sha256(data.encode()).hexdigest()


def compact(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def cases(env):
    for seed, count in BATCHES:
        options = dict(env, EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(count))
        families = [campaign.stream("draw", f, env=options) for f in campaign.FAMILIES]
        if any(len(batch) != count for batch in families):
            raise ValueError(f"wrong number of draws at {seed}")
        for i, batch in enumerate(zip(*families, strict=True)):
            for case in batch:
                yield seed, "draw", i, case
    for family in campaign.FAMILIES:
        for i, args in enumerate(campaign.BOUNDARIES[family]):
            yield BATCHES[-1][0], "edge", i, campaign.Case(family, *args)


def manifest(env):
    yield "seed\tkind\tindex\tfamily\tshape\tn\tk\tsource_sha256\tspec_sha256\tstructure_sha256"
    for seed, kind, i, c in cases(env):
        yield "\t".join(map(str, (
            seed, kind, i, c.family, c.shape, c.n, c.k, digest(c.render("source")),
            digest(compact(c.spec())), digest(c.structure()),
        )))


def check(rows, expected):
    for i, (line, frozen) in enumerate(zip(rows, expected, strict=True), 1):
        if line != frozen:
            raise ValueError(f"comparison changed on line {i}\nold {frozen}\nnew {line}")
    table = [row.split("\t") for row in rows[1:]]
    sources = {row[7] for row in table}
    structures = {(row[3], row[9]) for row in table}
    if (len(table), len(sources), len(structures)) != (309, 308, 138):
        raise ValueError("launch counts changed")
    print(f"{len(table)} inputs, {len(sources)} sources, {len(structures)} family shapes")
    print(dict(Counter(row[3] for row in table)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", help="emit the candidate manifest on stdout")
    args = parser.parse_args()
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=ROOT, check=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    with TemporaryDirectory() as work:
        rows = list(manifest(dict(env, EPHYRA_REGRESSIONS_DIR=work)))
    if args.print:
        print(*rows, sep="\n")
    else:
        check(rows, MANIFEST.read_text().splitlines())


if __name__ == "__main__":
    main()
