"""A5 scalar shadow probe. Run alone, outside any serial measurement."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import shutil
import sys
from time import monotonic_ns
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import (ARMS, FIT, HERE, PROVIDER, ROLES, ROOT, STAGE, canonical, digest,
                    direct, framework_replay, read, reference, require, resolution, same, validate)
from checkpoints import publish
from predecessor import lock

LIMITS = SimpleNamespace(seconds=90, rss_mib=4608)
CLOCKS = ("construction", "parts", "checking", "graph", "audit", "inventory")
STATIC = ("role", "imports", "file", "localDuplicates", "parts", "roots", "origins", "nodes")


def plan():
    return dict(schema="theseus-occurrences-1", case="scalar.000-reference",
                baseline="historical A5 commands and isolated shadow", roles=ROLES, arms=ARMS,
                denominator=dict(cases=23, modules=137, shadow_roles=2),
                control="Caller import mismatch and in-memory payload mutations",
                credits=0, adoption=False, limits=vars(LIMITS),
                kernel=dict(importLevel="private", isModule=True, trustLevel=0,
                            leakEnv=False, loadExts=False, options={}, threads=1))


def stage(src, folder, expected, writing):
    if writing:
        folder.mkdir()
    for name in STAGE:
        obj = folder / (name + ".olean")
        if writing:
            shutil.copyfile(src / obj.name, obj)
        same(digest(canonical(obj)), expected[name]["olean_sha256"], name)
        require(obj.read_bytes() == (src / obj.name).read_bytes(), f"changed bytes {name}")
    same(sorted(p.name for p in folder.iterdir()), sorted(m + ".olean" for m in STAGE), "stage")
    require(":" not in str(folder), "separator in LEAN_PATH")


def parse(line):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), "ambiguous record")
        return result
    return json.loads(line, object_pairs_hook=unique)


def controls(row):
    expected = dict(controls=["mismatched-imports", "changed-body", "stale-policy", "sibling-leak",
                              "shadowed-payload", "forbidden-edge", "missing-required"],
                    changedAcceptedByKernel=True, invalidRejectedInIsolation=True,
                    duplicate=[PROVIDER, "skip-duplicate"], mismatchedImports=direct("Client"),
                    skipped=[["probeUnsafe", "skip-unsafe"], ["probePartial", "skip-partial"]])
    same(row, expected, "mutation results")
    return expected


def compare(expected, row):
    for field in STATIC:
        require(row[field] == expected[field], f"isolated disagreement in {row['role']}/{field}")


def measurements(rows, arm, folder, isolated):
    clocks, imported, details, assumptions = [], [], {}, {}
    for role, row in zip(ROLES, rows, strict=True):
        same([row["arm"], row["role"], row["file"]], [arm, role, str(folder / (role + ".olean"))],
             "role binding")
        same(sorted(row), sorted((*STATIC, "arm", "newBase", "cacheHits", "ns", "eligibility_ns")),
             "shadow schema")
        require(row["parts"] == rows[0]["parts"], "unequal role bases")
        require(row["localDuplicates"] == rows[0]["localDuplicates"] and
                len(row["localDuplicates"]) == 1 and row["localDuplicates"][0][0] == FIT and
                type(row["localDuplicates"][0][1]) is bool, "expected two physical Fits proofs")
        if isolated is not None:
            compare(isolated[len(clocks)], row)
        stats, dependencies, active = validate(row)
        imported.append(active)
        details[role], assumptions[role] = stats, dependencies
        ns = row["ns"]
        same(sorted(ns), sorted(CLOCKS), "timing phases")
        require(all(type(v) is int and v >= 0 for v in ns.values()) and ns["checking"] > 0 and
                row["eligibility_ns"] == rows[0]["eligibility_ns"] > 0, "missing costs")
        fresh = arm != "immutable-base" or role == "Body"
        hits = len(imported[0] & active) if arm == "shared-graph" and role == "Facts" else 0
        same([row["newBase"], row["cacheHits"]], [fresh, hits], "wrong reuse boundary")
        clocks.append(dict(role=role, ns=ns, newBase=fresh, hits=hits))
    common = imported[0] & imported[1]
    require(common and FIT not in common, "overlap must exclude local proofs")
    timing = dict(eligibility_ns=rows[0]["eligibility_ns"], roles=clocks,
                  totals_ns={k: sum(row["ns"][k] for row in clocks) for k in CLOCKS})
    return dict(sharedExternal=len(common), roles=details, duplicate=rows[0]["localDuplicates"]), timing, assumptions


def command(out, arm, cmd, env, writing, log):
    path = out / (arm + ".log")
    if writing:
        start = monotonic_ns()
        try:
            lines = framework_replay.invoke(path, cmd, env, LIMITS, log)
        finally:
            log[-1].update(start_ns=start, end_ns=monotonic_ns())
            publish(out / (arm + ".json"), log[-1])
    else:
        log.append(read(out / (arm + ".json")))
        lines = path.read_text().splitlines()
    rec = log[-1]
    same(rec, dict(command=list(map(str, cmd)), log=path.name, status=0, log_sha256=digest(path),
                   wall_s=rec["wall_s"], peak_kib=rec["peak_kib"],
                   start_ns=rec["start_ns"], end_ns=rec["end_ns"]), "process evidence")
    require(0 < rec["peak_kib"] <= LIMITS.rss_mib * 1024 and
            0 < rec["wall_s"] <= LIMITS.seconds + 1 and
            0 <= (rec["end_ns"] - rec["start_ns"]) / 1e9 - rec["wall_s"] < 5 and
            (len(log) < 2 or log[-2]["end_ns"] < rec["start_ns"]), "limits or process overlap")
    return [parse(s) for s in lines]


def experiment(pilot, out, writing):
    def report(stem, data):
        path = out / (stem + ".json")
        if writing:
            publish(path, data)
        same(data, read(path), stem)

    ref, prefix, bases, src, stable = reference(pilot)
    report("reference", ref)
    folder = out / "objects"
    stage(src, folder, ref["files"], writing)
    env = dict(read(pilot / "context.json")["environment"],
               LEAN_PATH=os.pathsep.join(map(str, [folder, *bases])))
    invoked = [HERE / f for f in ("Shadow.lean", "run.py", "verify.py")]
    invoked += [Path(sys.modules[m].__file__) for m in
                ("framework_accept", "framework_replay", "predecessor", "checkpoints")]
    def identity():
        return dict(plan=plan(), pilot=str(pilot), inputs=ref["inputs"], out=str(out),
                    files={str(p.relative_to(ROOT)): digest(p) for p in invoked},
                    lean=digest(prefix / "bin/lean"), env=env)

    before = identity()
    report("identity", before)
    stages, costs = [], {}
    isolated = None
    for arm in ARMS:
        cmd = [prefix / "bin/lean", "-j1", "--run", HERE / "Shadow.lean", arm, src]
        rows = command(out, arm, cmd, env, writing, stages)
        stage(src, folder, ref["files"], False)
        if arm == "controls":
            control, = rows
            result = controls(control)
            continue
        details, timing, assumptions = measurements(rows, arm, folder, isolated)
        require(timing["eligibility_ns"] + sum(timing["totals_ns"].values()) <=
                stages[-1]["wall_s"] * 1e9, "timer accounting")
        costs[arm] = timing
        if isolated is None:
            files = resolution(rows[0]["parts"], [folder, *bases])
            isolated, accepted, axioms = rows, details, assumptions
            report("axioms", axioms)
        else:
            same(details, accepted, "arm validation")
            same(assumptions, axioms, "per-node axiom dependencies")
    stable()
    same(identity(), before, "experiment inputs")
    summary = dict(costs=costs, stages=stages, details=accepted, controls=result,
                   importModules=len(isolated[0]["parts"]), importParts=len(files),
                   importBytes=sum(p.stat().st_size for p in files),
                   plan=plan(), provenance={p: digest(out / (p + ".json"))
                                            for p in ("reference", "identity", "axioms")})
    report("summary", summary)
    same(sorted(p.name for p in out.iterdir()),
         sorted(["objects", "identity.json", "summary.json", "reference.json", "axioms.json", "lock",
                 *(a + ext for a in ARMS for ext in (".json", ".log"))]), "evidence inventory")
    print(json.dumps(dict(shadow=accepted, historicalCases=len(ref["cases"]), credits=0, adoption=False)))


def main():
    require(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == ROOT,
            "use python3 -I -B from the repository root")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("plan", "run", "check"))
    cli.add_argument("out", nargs="?", type=canonical)
    cli.add_argument("--pilot", type=canonical)
    args = cli.parse_args()
    if args.action == "plan":
        print(json.dumps(plan(), indent=2))
        return
    out, pilot = args.out, args.pilot
    if not out or not pilot:
        cli.error("provide OUT --pilot PILOT")
    for root in (ROOT, pilot):
        require(not root.is_relative_to(out) and not out.is_relative_to(root), "use private output")
    writing = args.action == "run"
    with lock(pilot / "lock"):
        if writing:
            require(shutil.disk_usage(out.parent).free >= 4 * 2**30, "disk reserve")
            out.mkdir()
        with lock(out / "lock", create=writing):
            experiment(pilot, out, writing)


if __name__ == "__main__":
    main()
