"""One development job. Never schedules a pair, a repeat or a baseline gate."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures as f


def put(path, data):
    with path.open("xb") as stream:
        stream.write(data)


def schedule(gen, out, lean):
    # Reuse the public native, proof and control recipes. Keep kernel replay
    # separate from this development check, including the historical retries.
    for name, argv, artifact in gen.stages(True):
        if name.startswith("replay-"):
            continue
        command = [arg.format(out=out, cli=gen.CLI) for arg in argv]
        if command[3] == "lean":
            command[3] = str(lean)
        yield name, command, artifact


def audit(gen, source, log):
    names = re.findall(r"^'Stress\.(\w+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
    f.roots(names)
    gen.check_axioms(source, log, "Stress")
    # Drop the observed provider report. Keep all source and declared
    # expectations intact, so neither side defines its own denominator.
    missing = re.sub(r"^'Stress\.provider'.*\n", "", log, count=1, flags=re.M)
    try:
        gen.check_axioms(source, missing, "Stress")
    except ValueError as ex:
        f.require("missing or unexpected audit entries" in str(ex) and "provider" in str(ex),
                  "wrong missing-root diagnostic")
        return names
    raise ValueError("accepted missing provider root")


def support(folder, out):
    obj = folder / "BranchPlan.olean"
    src = f.digest(f.HERE / "BranchPlan.lean")
    f.require((folder / "inputs").read_text().split()[0] == src, "changed plan support")
    f.require((folder / "outputs").read_text().split()[0] == f.digest(obj), "changed plan object")
    put(out / obj.name, obj.read_bytes())
    return dict(source=src, path=str(obj), object=f.digest(out / obj.name))


def run(args, gen):
    out = args.out.resolve()
    f.require(not out.is_relative_to(f.ROOT) and "{" not in str(out) and "}" not in str(out)
              and os.pathsep not in str(out), "use a new external directory")
    recipe, sources = f.fixture(gen, args.n, args.arm)
    book = f.catalog(gen)
    f.require(f.encode(book) == args.catalog.read_bytes() and book["entries"].count(recipe) == 1,
              "catalog mismatch")
    env = gen.environment()
    lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=f.ROOT, env=env, text=True).strip())
    env.update(LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"], CLANGXX="clang++-22", TMPDIR=str(out))
    settings = {k: env[k] for k in ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_NUM_THREADS", "CLANGXX", "TMPDIR")}
    out.mkdir()
    for name, text in sources.items():
        put(out / name, text.encode())
    helper = support(args.support.resolve(), out) if args.arm == "lazy" else {}
    launch = dict(recipe=recipe, catalog=f.digest(args.catalog), env=settings, support=helper,
                  lean=str(lean), executable=f.digest(lean), cli=f.digest(gen.CLI))
    put(out / "input.json", f.encode(launch))
    rows = []
    try:
        for stage in schedule(gen, out, lean):
            name, command, artifact = stage
            row = gen.M.execute(out, name, command, artifact, env, gen.CLI)
            rows.append(row)
            reason = gen.check_row(out, recipe, row, stage)
            f.require(reason is None, f"{name}: {reason}")
            if name in ("proof", "adapter", "link"):
                row["sampled_hb"] = gen.profile_units(out / (name + ".json"))
            if name == "audit":
                row["roots"] = audit(gen, sources["Audit.lean"], (out / "audit.log").read_text())
            if name.startswith("freshness-"):
                module = name.split("-")[1] + ".lean"
                row["native"] = gen.size(module, (out / module).read_text())
                f.require(row["native"]["sha256"] == rows[-2]["artifact"], "readback changed object")
        for name, text in sources.items():
            f.require((out / name).read_bytes() == text.encode(), "mutated input " + name)
        for row in rows:
            if "native" in row:
                name = row["stage"].split("-")[1] + ".lean"
                f.require(row["native"]["sha256"] == f.digest(out / name), "changed translation")
    finally:
        put(out / "stages.json", f.encode(rows))
    summary = dict(case=recipe["case"], arm=args.arm, stages=f.digest(out / "stages.json"),
                   primary=next(r for r in rows if r["stage"] == "proof"),
                   wrongResultRejected=True, missingRootRejected=True, acceptance=False, replay=False)
    put(out / "summary.json", f.encode(summary))
    print(recipe["case"], args.arm, "development checks passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalog", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("axis", choices=[f.AXIS])
    p.add_argument("n", type=int, choices=f.SIZES)
    p.add_argument("arm", choices=f.ARMS)
    p.add_argument("--support", type=Path)
    opts = p.parse_args()
    if bool(opts.support) != (opts.arm == "lazy"):
        p.error("only the planned arm takes --support")
    run(opts, f.setup())
