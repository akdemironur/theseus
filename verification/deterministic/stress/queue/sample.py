"""One fresh Queue fixture against an existing build. No historical check or replay."""
import argparse
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures as f


def put(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("xb") as stream:
        stream.write(data)


def stages(lean, cli, out):
    here = ["/usr/bin/env", "-C", str(out)]
    for name, source, flags in (("Library", f.QUEUE, ["--library"]),
                                ("Program", "case.cpp", ["--link", f.QUEUE])):
        cmd = here + [str(cli), "import", source, name + ".lean", "--name", "Stress." + name.lower(), *flags]
        yield "import-" + name, cmd + ["--write"], name + ".lean"
        yield "check-" + name, cmd, None
    base = here + [str(lean), "-j1", "-DmaxHeartbeats=25000000", "-R", str(out)]
    for module in ("Library", "Program", "Proof", "Link", "Witness", "Audit"):
        name = module.lower()
        opts = [] if name not in ("proof", "link") else [
            "--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=100000", f"-Dtrace.profiler.output={out}/{name}.json"]
        yield name, base + opts + ["-o", module + ".olean", module + ".lean"], module + ".olean"
    yield "wrong", base + ["Wrong.lean"], None


def wrong(arm, log):
    if log.count("error:") != 1 or "Wrong.lean:" not in log:
        return False
    if arm == "lazy":
        return "queue plan has a wrong result" in log
    return "error: unsolved goals" in log and ".correct" in log and "⊢" in log and "24" in log.rsplit("⊢", 1)[1]


def observe_roots(gen, source, log):
    names = re.findall(r"^'Stress\.(\w+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
    f.roots(names)
    gen.check_axioms(source, log, "Stress")
    # Drop one observed entry without altering the expected inventory.
    try:
        f.roots(names[:-1])
    except ValueError:
        return names
    raise ValueError("missing expected root was accepted")


def observe(gen, out, recipe, row):
    name = row["stage"]
    log = (out / (name + ".log")).read_text()
    f.require(not row["timeout"] and row["peak_kib"], "incomplete stage " + name)
    if name == "wrong":
        f.require(row["returncode"] == 1 and wrong(recipe["arm"], log), "wrong-result control")
        return
    f.require(row["returncode"] == 0, "failed stage " + name)
    if name.startswith(("import-", "check-")):
        module = name.split("-")[1]
        src = f.QUEUE if module == "Library" else "case.cpp"
        path = out / (module + ".lean")
        f.require(log.strip() == f"Checked {src} as Stress.{module.lower()} in {path.name}", "translation")
        text = path.read_text()
        for dep in {f.QUEUE, src}:
            f.require(f"-- {dep} SHA256 " + recipe["inputs"][dep]["sha256"] in text, "stale translation")
        row["native"] = gen.size(path.name, text)
    if name in ("proof", "link"):
        row["sampled_hb"] = gen.profile_units(out / (name + ".json"))
    if name == "audit":
        row["roots"] = observe_roots(gen, (out / "Audit.lean").read_text(), log)
        row["removedRootRejected"] = True


def run(args, gen):
    out = args.out.resolve()
    f.require(not out.is_relative_to(f.ROOT), "use an external output directory")
    recipe, src = f.fixture(gen, args.axis, args.n, args.arm)
    book = json.loads(args.catalog.read_bytes())
    f.require(f.encode(book) == args.catalog.read_bytes() and book == f.catalog(gen)
              and book["entries"].count(recipe) == 1, "changed launch inputs")
    out.mkdir()
    for name, text in src.items():
        put(out / name, text.encode())
    # Expose only the named support object, with no sibling client modules.
    support = {}
    if args.arm == "lazy":
        s = args.support.resolve()
        source = f.digest(f.HERE / "QueuePlan.lean")
        f.require((s / "inputs").read_text().split()[0] == source, "changed plan support")
        obj = s / "QueuePlan.olean"
        put(out / obj.name, obj.read_bytes())
        support = dict(source=source, path=str(obj), object=f.digest(obj))
    toolchain = (f.ROOT / "lean-toolchain").read_text().strip()
    tool = toolchain.replace("/", "--").replace(":", "---")
    lean = Path.home() / ".elan/toolchains" / tool / "bin/lean"
    dirs = ["", "iris/Iris", "Qq", "batteries"]
    paths = [str((f.ROOT / ".lake/packages" / d if d else f.ROOT) / ".lake/build/lib/lean") for d in dirs]
    settings = dict(LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=toolchain,
                    LEAN_PATH=os.pathsep.join([str(out), *paths]), CLANGXX="clang++-22", TMPDIR=str(out))
    env = dict(os.environ, **settings)
    put(out / "input.json", f.encode(dict(recipe=recipe, catalog=f.digest(args.catalog), env=settings,
        support=support, lean=str(lean), executable=f.digest(lean), cli=f.digest(gen.CLI))))
    rows = []
    try:
        for name, command, target in stages(lean, gen.CLI, out):
            row = gen.M.execute(out, name, command, target, env, gen.CLI)
            rows.append(row)
            observe(gen, out, recipe, row)
        for name, text in src.items():
            f.require((out / name).read_bytes() == text.encode(), "mutated input " + name)
        for module in ("Library", "Program"):
            hashes = [r["native"]["sha256"] for r in rows if r["stage"].endswith("-" + module)]
            f.require(hashes == [f.digest(out / (module + ".lean"))] * 2, "changed translation")
    finally:
        put(out / "stages.json", f.encode(rows))
    summary = dict(case=recipe["case"], arm=args.arm, stages=f.digest(out / "stages.json"),
                   primary=next(r for r in rows if r["stage"] == "proof"),
                   wrongResultRejected=True, missingRootRejected=True, acceptance=False, replay=False)
    put(out / "summary.json", f.encode(summary))
    print(recipe["case"], recipe["arm"], "development checks passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalog", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("axis", choices=f.AXES)
    p.add_argument("n", type=int, choices=f.SIZES)
    p.add_argument("arm", choices=f.ARMS)
    p.add_argument("--support", type=Path)
    opts = p.parse_args()
    if bool(opts.support) != (opts.arm == "lazy"):
        p.error("only the planned arm takes --support")
    run(opts, f.setup())
