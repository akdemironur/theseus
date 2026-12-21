"""Add command costs to three edited public proof files per case. Local diagnostic only."""
import argparse
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ranked
import check_ranked as prior
from ranked import trial, src
from check import canonical, digest, require, same, text

ARMS = ("direct", "declaration", "subproof")
FLAGS = ["lean", "-j1", "-DElab.async=false"]
METER = "ModuleCost"
HERE = Path(__file__).resolve().parent


def plain(case, arm):
    require(arm in ARMS, "unknown arm")
    if arm != "direct":
        return ranked.parent(case.name, arm)
    code = src.version(case.name, "direct")
    code = src.snapshots.once(code, "import Reuse" + case.name, "import Rank" + case.name)
    return src.snapshots.once(code, "refine ⟨fixed _ _,rfl,rfl,rfl,rfl,",
                              "refine ⟨fixed _ _,rfl,rfl,rfl,oldRanking a,")


def wrap(code):
    """These particular sources put every command on a new unindented line."""
    code = src.snapshots.once(code, "import Observers\n", "import Observers\nimport ModuleCost\n")
    pieces = []
    for line in code.splitlines(keepends=True):
        if not line.isspace() and not line.startswith((" ", "import ", "cost_theorem ")):
            line = "cost_cmd " + line
        pieces.append(line)
    return "".join(pieces)


def proposals(base, case, arm):
    paths = []
    if arm != "direct":
        paths.append(base / "getters" / ("getter" + case.side + ".dag.json"))
    if arm == "subproof":
        paths.extend(base / "nodes" / (case.name.lower() + ext) for ext in (".json", ".dag.json"))
    for p in paths:
        expected = prior.PROOFS[p.name] if p.name.endswith(".dag.json") else digest(prior.SRC / p.name)
        same(digest(p), expected, "proposal " + p.name)
    return paths


def inputs(base, arm):
    result = {}
    for case in prior.CASES:
        files = proposals(base, case, arm)
        header = "".join(f"-- {p.name} SHA256 {digest(p)}\n" for p in sorted(files))
        result.update({p.name: p.read_bytes() for p in files})
        result["Measured" + case.name + ".lean"] = (header + wrap(plain(case, arm))).encode()
    return result


def audit_files(target, arm):
    files = trial.audit_inputs(target, "direct" if arm == "direct" else "subproof")
    if arm == "declaration":
        del files["Retained"]
    if arm == "subproof":
        files["RankAudit"] = (ranked.SRC / "RankAudit.lean").read_bytes()
    return {k if k.endswith(".json") else k + ".lean": v for k, v in files.items()}


def compile_args(folder, module):
    return [*FLAGS, "-R", folder, "-o", folder / (module + ".olean"), folder / (module + ".lean")]


def compare_args(out, case, arm):
    name = "Measured" + case.name + ".olean"
    return ["lean", "-j1", "--run", HERE.parent / "stress/Judgments.lean",
            out / "direct" / name, out / arm / name, *case.roots()]


def search(*dirs):
    return os.pathsep.join(map(str, dirs))


def run(base, out):
    from check_whole import support
    require(Path.cwd() == src.ROOT and sys.flags.isolated and sys.dont_write_bytecode, "use python3 -IB at root")
    require(out.is_absolute() and out == out.resolve() and not out.is_relative_to(src.ROOT)
            and not out.is_relative_to(base) and ":" not in str(out), "external destination")
    before = support(base)
    out.mkdir()
    trial.write(out / "support.json", trial.encode(before))
    meter = out / "meter"
    trial.write(meter / "ModuleCost.lean", (ranked.SRC / "ModuleCost.lean").read_bytes())
    shared = base / "support"
    ranked.compile_unit(out / "meter-logs", meter, METER, str(shared))
    trial.replay(out / "meter-logs", meter, search(meter, shared), [METER])
    for arm in ARMS:
        target, logs = out / arm, out / (arm + "-logs")
        for leaf, data in inputs(base, arm).items():
            trial.write(target / leaf, data)
        for name in src.NAMES:
            ranked.compile_unit(logs, target, name, search(meter, shared))
        checks = out / (arm + "-checks")
        path = search(checks, target, meter, shared, base / "libraries")
        audits = []
        for leaf, data in audit_files(target, arm).items():
            trial.write(checks / leaf, data)
            if leaf.endswith(".lean"):
                mod = Path(leaf).stem
                ranked.compile_unit(logs, checks, mod, path)
                audits.append(mod)
        trial.replay(logs, checks, path, [*src.NAMES, *audits])
        if arm != "direct":
            for case in prior.CASES:
                trial.job(logs, "goals" + case.name, src.ROOT, compare_args(out, case, arm))
    same(support(base), before, "dependencies during measurement")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ranked", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    run(canonical(args.ranked), args.out)
