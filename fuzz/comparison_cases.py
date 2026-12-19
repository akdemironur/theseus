"""Reproduce Ephyra draws and verify all frozen digests before proof search."""
import csv
import json
import os

from proof_campaign import BOUNDARIES, Case, ROOT, stream
from source_views import digest


DENOMINATORS = {
    "reference": 17, "branch": 18, "framed": 17, "loop": 19, "guard": 17,
    "reverse": 20, "queue": 20, "dynamic": 21, "unique": 19, "list": 19,
    "mini": 19, "history": 19, "refarray": 20, "search": 23, "ring": 20, "fifo": 21,
}


def frozen(family, point=None):
    """Recover the original comparison rows before attempting any proofs."""
    with (ROOT / "verification/draws.tsv").open() as text:
        rows = [row for row in csv.DictReader(text, delimiter="\t") if row["family"] == family]
    plan = []
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    for seed, count in ((20261218, 6), (8731209, 6), (20261219, 3)):
        settings = dict(env, EPHYRA_SEED=str(seed), EPHYRA_TESTS=str(count),
                        EPHYRA_REGRESSIONS_DIR=os.environ["EPHYRA_REGRESSIONS_DIR"])
        batch = stream("draw", family, env=settings)
        if len(batch) != count:
            raise ValueError("incomplete draw batch")
        plan += [(seed, "draw", i, c) for i, c in enumerate(batch)]
    plan += [(20261219, "edge", i, Case(family, *args))
             for i, args in enumerate(BOUNDARIES[family])]
    if len(plan) != DENOMINATORS[family]:
        raise ValueError("comparison denominator changed")
    tasks = []
    for row, (seed, origin, i, c) in zip(rows, plan, strict=True):
        key = f"{seed}:{i}" if origin == "draw" else f"edge-{i}"
        if (row["seed"] != str(seed) or row["kind"] != origin or row["index"] != str(i)
                or (c.shape, c.n, c.k) != tuple(int(row[s]) for s in ("shape", "n", "k"))
                or row["source_sha256"] != digest(c.render("source"))
                or row["spec_sha256"] != spec_hash(c.spec())
                or row["structure_sha256"] != digest(c.structure())):
            raise ValueError(f"frozen {family} mismatch at {key}")
        if not point or point == key:
            tasks.append((c, key))
    if not tasks:
        raise ValueError(f"no frozen row for {family} at {point}")
    return tasks


def spec_hash(spec):
    return digest(json.dumps(spec, sort_keys=True, separators=(",", ":")))
