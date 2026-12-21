"""Lexical sensitivity of the four proof routes. Use the project's tokenization."""
from hashlib import sha256
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[3]
METER = "scripts/framework_measure.py"
PINS = {
    METER: "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "tests/framework/views/MatchQueue.lean": "91603bb734d19b5b31195217a00986070c07bd2f5940b90c4c92b65141a68319",
    "tests/framework/views/MatchUnique.lean": "1b96efd6fc5ef788cb4002e664d3734fec1117fdebcf751795c68cc474f66add",
    "tests/framework/views/MatchAudit.lean": "64c11702d42d6792a326e9d850bb877210fdca7a610ac037577b13f296dd4629",
    "tests/framework/views/RefineQueue.lean": "1bac63bc51406071153222520bd29dc67e83d3dd010803398d9d61ece7edc620",
    "tests/framework/views/RefineUnique.lean": "aab447bcd70afe3056baa5a7cd3e49c324f8a803d1ead3315a922e30f304983c",
    "Theseus/Framework/SpatialPlan.lean": "6be616b08cad565ba2fb583ab4dabfed9c2c403fb02062a1e30d5f98973d67ce",
    "Theseus/Framework/Refinement.lean": "b4a2868c1c3b4dcba1995c205fec23759cf4bcdcae731ea80d6a1fa5c98e8d4e",
}
ARMS = ("direct", "matcher", "adapter", "both")
# First and last line included. Preserve both linked clients per choice.
SITES = {
    "Queue": dict(fixed=[(1, 25), (36, 120), (125, 154), (212, 212)],
                  pick=[(26, 31), (32, 35)], methods=[(i, i) for i in range(121, 125)],
                  links=155, extra=[(1, 73), (148, 148)]),
    "Unique": dict(fixed=[(1, 60), (74, 99), (106, 142), (214, 214)],
                   pick=[(61, 68), (69, 73)], methods=[(100, 100), (101, 101), (102, 103), (104, 105)],
                   links=143, extra=[(1, 15), (108, 182), (216, 216)]),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read():
    files = {}
    for path, pin in PINS.items():
        raw = (ROOT / path).read_bytes()
        require(sha256(raw).hexdigest() == pin, f"stale input {path}")
        if path != METER:
            files[Path(path).stem] = raw.decode()
    return files


def report():
    files = read()
    meter = runpy.run_path(str(ROOT / METER))
    counts = {}
    for name, src in files.items():
        clean = meter["strip_comments"](src, ".lean")
        require(len(clean.split("\n")) == len(src.split("\n")), "line drift")
        for i, line in enumerate(clean.split("\n")[:len(src.splitlines())], 1):
            counts[name, i] = len(meter["WORD"].findall(line))

    def take(name, ranges):
        lines = [(name, i) for a, b in ranges for i in range(a, b + 1)]
        require(len(set(lines)) == len(lines) and set(lines) <= counts.keys(), "invalid line selection")
        return set(lines)

    def total(selected):
        return sum(counts[key] for key in selected)

    tables = {}
    for shape, sites in SITES.items():
        target, support = "Match" + shape, "Refine" + shape
        extra = take(support, sites["extra"])
        rows = {}
        union = set()
        for i, label in enumerate(ARMS):
            start = sites["links"] + 2*i
            choice = sites["pick"][i % 2]
            method = sites["methods"][i]
            text = files[target].splitlines()
            for j in [method[0], start, start + 1]:
                require(text[j-1].split()[1] == label + ("" if j < start else
                        ("AB" if shape == "Queue" else "BC")[j-start]), "misassigned route")
            body = take(target, [*sites["fixed"], choice, method, (start, start + 1)])
            charged = body | (extra if i >= 2 else set())
            union.update(charged)
            rows[label] = dict(pick=total(take(target, [choice])), local=total(body),
                               withAdapter=total(charged))
        tables[shape] = dict(rows=rows, adapter=total(extra), union=total(union),
                             omitted=total(k for k in counts if k[0] in (target, support) and k not in union))
    whole = {n: total(k for k in counts if k[0] == n) for n in files}
    for shape, table in tables.items():
        require(table["union"] + table["omitted"] == whole["Match" + shape] + whole["Refine" + shape],
                "missing whole-file charge")
    return dict(shapes=tables, whole=whole,
                pins=PINS, paired=False, acceptance=False)


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
