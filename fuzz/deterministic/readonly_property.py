#!/usr/bin/env python3
"""One opt-in read-only C++ property with separate caller, body and link."""
from argparse import ArgumentParser
from dataclasses import asdict
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from readonly_cases import BOUNDARIES, ROLES, Input
from residual_property import (BINARY, ROOT, check_axioms, compile_module, digest, require,
                               run, screen, write)

SUPPORT = ("ScalarBind", "ScalarOrders", "ScalarRead", "ScalarCall", "ScalarFlow",
           "ScalarLaws", "ScalarInfer", "RangeReads", "RangeLocals")
REVIEW = ("KernelDeps", "AuditModules", "AuditParts")


def describe(case):
    result = case.oracle()
    require(0 <= result <= case.length <= len(case.array) == 4 and
            (not case.ordered or sorted(case.array) == case.array), "ineligible generated case")
    return dict(case=asdict(case), symbol=case.symbol, array=case.array, length=case.length,
                key=case.key, order=case.order, allowed=[result])


def choose(args, record, env):
    def stream(stage, *args_):
        run(args.out, record, stage, args.out / "proofs", *args_, env=env)
        raw = record["commands"][stage]["stdout"]
        return [Input(*map(int, line.split())) for line in raw.splitlines()]

    cases = stream("draw", "draw", "search")
    record["draws"] = [describe(c) for c in cases]
    require(len(cases) == 32 and len({c.shape for c in cases}) >= 5 and
            len({c.length for c in cases}) >= 4 and len({c.source() for c in cases}) >= 24,
            "insufficient draw diversity")
    record["edges"] = [describe(Input(*row)) for row in BOUNDARIES]
    # A synthetic off-by-one result on this exact shape, length and key.
    # Prefer a smaller encoding without changing empty versus nonempty output.
    trial = max(cases, key=lambda c: c.packed)
    trail = [asdict(trial)]
    while True:
        children = stream(f"shrink-{len(trail)}", "shrink", "search", *trial.triple())
        for c in children:
            describe(c)
            require(c.shape == trial.shape, "shrinker changed shape")
        eligible = [c for c in children if c.selector == trial.selector and c.packed < trial.packed
                    and bool(c.oracle()) == bool(trial.oracle())]
        if not eligible:
            break
        trial = min(eligible, key=lambda c: c.packed)
        trail.append(asdict(trial))
    require(len(trail) > 1, "no preserving synthetic shrink")
    record["syntheticShrink"] = trail
    if args.index is not None:
        record["index"] = args.index
        return cases[args.index]
    record["boundary"] = args.boundary
    return Input(*BOUNDARIES[args.boundary])


def observe(out, record, env):
    folder = out / "input"
    cli = env["THESEUS"]
    expected = str(record["selection"]["allowed"][0])
    fixed = run(folder, record, "fixed", cli, "case.cpp", env=env)
    require(fixed == f"ok {expected}\n", "incorrect fixed observation")
    bounds = ["--fuel", "2000", "--nodes", "500000", "case.cpp"]
    record["coalesced"] = False
    try:
        expanded = run(folder, record, "all", cli, "--all", *bounds, env=env)
    except ValueError:
        first = record["commands"]["all"]
        if (first["status"] != 6 or first["stderr"] or
                first["stdout"] not in ("incomplete nodes\n", "incomplete nodes\n" + fixed)):
            raise
        record["coalesced"] = True
        expanded = run(folder, record, "coalesced", cli, "--all", "--coalesce", *bounds, env=env)
    require(expanded == "complete\n" + fixed, "incomplete or incorrect model observations")
    native = run(folder, record, "native", out / "proofs", "native", "case.cpp", env=env)
    require(native.splitlines() == [expected] * 4, "GCC or Clang disagrees with the oracle")


def check_refusal(role, reason, log):
    expected = (["case body.continueWith.reads"] if role == "BadCaller" else
                ["case isFalse", "case isTrue"] if reason.startswith("prefix update") else
                ["case rest.rest.rest.body"])
    lines = log.splitlines()
    errors = [i for i, line in enumerate(lines) if "error:" in line]
    require(len(errors) == len(expected) and
            all(f"{role}.lean:" in lines[i] and lines[i].endswith("error: " + reason)
                and i + 1 < len(lines) and lines[i+1] == branch
                for i, branch in zip(errors, expected)), f"wrong refusal for {role}")


def reject(out, record, env, role, content, deps, reason):
    screen(content)
    folder = out / role
    folder.mkdir()
    source, obj = folder / (role + ".lean"), folder / (role + ".olean")
    source.write_text(content)
    path = os.pathsep.join([str(out / name) for name in deps] + [env["LEAN_PATH"]])
    record["paths"][role] = path
    log = run(ROOT, record, role, "lean", "-j1", "-DmaxHeartbeats=25000000", "-R", folder,
              "-o", obj, source, env=dict(env, LEAN_PATH=path), status=1)
    require(not obj.exists(), f"unexpected output for {role}")
    check_refusal(role, reason, log)


def verify(out, record, env, case, program):
    def build(name, text, deps=()):
        return compile_module(out, record, env, name, text, deps)

    build("Program", program)
    build("ScalarReturn", (HERE / "ScalarReturn.lean").read_text())
    build("Contract", case.contract(), ("Program",))
    build("Caller", case.caller(), ROLES[:3])
    reject(out, record, env, "BadCaller", case.caller(True), ROLES[:3],
           "call operands disagree with the imported arguments")
    build("Body", case.body(), ("Program",))
    reason = ("the result predicate must partition the observed comparison at the read index"
              if case.ordered else "prefix update disagrees with the path")
    reject(out, record, env, "BadBody", case.body(True), ("Program",), reason)
    build("Link", case.link(), ROLES[:5])
    review = case.audit()
    result = build("Audit", review, ROLES[:6])
    record["axiom_reports"] = check_axioms(review, result, "Query")
    require(record["axiom_reports"] == 4, "missing roots")
    path = os.pathsep.join([str(out / role) for role in ROLES] + [env["LEAN_PATH"]])
    record["paths"]["kernel"] = path
    log = run(ROOT, record, "kernel", "leanchecker", "-v", *ROLES, env=dict(env, LEAN_PATH=path))
    require(sorted(log.splitlines()) == sorted(f"replaying {name}" for name in ROLES),
            "module acknowledgement mismatch")


def probe(args, record):
    out = args.out
    for d in ("input", "tmp", "regressions", "support"):
        (out / d).mkdir()
    env = {k: os.environ[k] for k in ("HOME", "ELAN_HOME", "PATH") if k in os.environ}
    env.update(TMPDIR=str(out / "tmp"), EPHYRA_REGRESSIONS_DIR=str(out / "regressions"),
               EPHYRA_SEED=str(args.seed), EPHYRA_TESTS="32", LEAN_NUM_THREADS="1",
               CLANGXX=os.environ.get("CLANGXX", "/usr/bin/clang++-22"),
               CXX=os.environ.get("CXX", "/usr/bin/g++"), THESEUS=str(out / "theseus"))
    private = out / "support"
    (private / "Theseus").symlink_to(args.support / "Theseus", target_is_directory=True)
    (private / "tests").symlink_to(args.audit / "tests", target_is_directory=True)
    for name, src in (("theseus", ROOT / ".lake/build/bin/theseus"), ("proofs", BINARY)):
        shutil.copy2(src, out / name)
        require(digest(src) == digest(out / name), f"changed binary {name}")
    record.update(environment=env.copy(), seed=args.seed, timeout_s=240, command_heartbeats=25000000)
    sources = [Path(__file__).resolve(), HERE / "ScalarReturn.lean", HERE / "readonly_cases.py",
               HERE / "residual_property.py", ROOT / "scripts/axiom_report.py", ROOT / "lean-toolchain",
               ROOT / "lake-manifest.json", ROOT / "Theseus/Frontend/Import.lean", out / "proofs", out / "theseus"]
    sources += [ROOT / "fuzz" / name for name in ("proof_campaign.py", "source_views.py",
                "Cargo.lock", "Cargo.toml", "examples/proofs.rs", "native.rs")]
    for group, names in (("Theseus/Framework", SUPPORT), ("tests/framework", REVIEW)):
        for name in names:
            sources.extend([ROOT / group / (name + ".lean"), private / group / (name + ".olean")])
    record["pins"] = {str(p): digest(p) for p in sources}
    case = choose(args, record, env)
    record["selection"] = describe(case)
    libs = run(ROOT, record, "lean-path", "lake", "env", "printenv", "LEAN_PATH", env=env).strip()
    require(all(Path(d).is_absolute() and not any((Path(d) / (r + ".olean")).exists() for r in ROLES)
                for d in libs.split(os.pathsep)), "non-absolute path or prebuilt local proof")
    for name, exe in (("lean", "lean"), ("gcc", env["CXX"]), ("clang", env["CLANGXX"])):
        run(ROOT, record, name + "-version", exe, "--version", env=env)
    env["LEAN_PATH"] = os.pathsep.join((str(private), libs))
    folder = out / "input"
    (folder / "case.cpp").write_text(case.source())
    shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")
    (folder / "lakefile.toml").write_text('name = "checkedQuery"\n')
    command = [env["THESEUS"], "import", "case.cpp", "Program.lean", "--name", "Query.program"]
    run(folder, record, "write", *command, "--write", env=env)
    program = (folder / "Program.lean").read_text()
    run(folder, record, "read", *command, env=env)
    record["source"] = digest(folder / "case.cpp")
    record["translation"] = digest(folder / "Program.lean")
    require(record["source"] in program and program == (folder / "Program.lean").read_text(),
            "stale translation")
    observe(out, record, env)
    verify(out, record, env, case, program)
    require(record["pins"] == {str(p): digest(p) for p in sources}, "changed inputs")
    record["generated"] = {str(p.relative_to(out)): digest(p) for p in sorted(out.glob("*/*.lean"))}
    record["accepted"] = True


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("out", type=lambda p: Path(p).resolve())
    parser.add_argument("--support", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--audit", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--seed", type=int, default=8731209)
    selector = parser.add_mutually_exclusive_group(required=True)
    selector.add_argument("--index", type=int, choices=range(32))
    selector.add_argument("--boundary", type=int, choices=range(len(BOUNDARIES)))
    args = parser.parse_args()
    require(0 <= args.seed < 2**64, "seed outside u64")
    require(all(path not in args.out.parents for path in (ROOT, args.support, args.audit)),
            "use a new external working directory")
    args.out.mkdir()
    record = dict(accepted=False, property="read-only-v1", argv=sys.argv, cwd=str(Path.cwd()))
    try:
        probe(args, record)
    finally:
        write(args.out / "record.json", record)
    print(json.dumps({k: record[k] for k in ("accepted", "seed", "selection", "axiom_reports")}))


if __name__ == "__main__":
    main()
