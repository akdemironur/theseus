"""One public development sample in an unused output location. No replays."""
import argparse
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixtures as f


def put(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(content)


def stages(lean, cli, out):
    here = ["/usr/bin/env", "-C", str(out)]
    for module, source, flags in (("Library", "prefix.hpp", ["--library"]),
                                  ("Program", "case.cpp", ["--link", "prefix.hpp"])):
        cmd = here + [str(cli), "import", source, module + ".lean",
                      "--name", "Stress." + module.lower(), *flags]
        yield "import-" + module, cmd + ["--write"], module + ".lean"
        yield "check-" + module, cmd, None
    base = here + [str(lean), "-j1", "-DmaxHeartbeats=25000000", "-R", str(out)]
    for module in ("Library", "Program", "Proof", "Link", "Witness", "Audit"):
        name = module.lower()
        opts = [] if name not in ("proof", "link") else [
            "--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=100000", f"-Dtrace.profiler.output={out}/{name}.json"]
        yield name, base + opts + ["-o", module + ".olean", module + ".lean"], module + ".olean"
    yield "wrong", base + ["Wrong.lean"], None


def wrong(log):
    return (log.count("error:") == 1 and "Wrong.lean:" in log and "error: Type mismatch" in log
            and "linked.left" in log and "24" in log and "25" in log)


def observe_roots(gen, source, log):
    names = re.findall(r"^'Stress\.(\w+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
    f.roots(names)
    gen.check_axioms(source, log, "Stress")
    try:
        f.roots(names[:-1])
    except ValueError:
        return names
    raise ValueError("incomplete audit accepted")


def observe(gen, out, recipe, row):
    stage = row["stage"]
    log = (out / (stage + ".log")).read_text()
    f.require(not row["timeout"] and row["peak_kib"], "incomplete stage " + stage)
    if stage == "wrong":
        f.require(row["returncode"] == 1 and wrong(log), "wrong-result control")
        return
    f.require(row["returncode"] == 0, "failed stage " + stage)
    if stage.startswith(("import-", "check-")):
        module = stage.split("-")[1]
        src = "prefix.hpp" if module == "Library" else "case.cpp"
        path = out / (module + ".lean")
        f.require(log.strip() == f"Checked {src} as Stress.{module.lower()} in {path.name}", "translation")
        text = path.read_text()
        for dep in {"prefix.hpp", src}:
            f.require(f"-- {dep} SHA256 " + recipe["inputs"][dep]["sha256"] in text, "stale translation")
        row["native"] = gen.size(path.name, text)
    if stage in ("proof", "link"):
        row["sampled_hb"] = gen.profile_units(out / (stage + ".json"))
    if stage == "audit":
        row["roots"] = observe_roots(gen, (out / "Audit.lean").read_text(), log)
        row["removedRootRejected"] = True


def isolate(support, out, arm):
    # Expose only the law compiler and dependency tracer. In particular the
    # original two-child client and all successful proofs stay invisible.
    inputs = {"CompositionMode": f.ROOT / "tests/framework/lifetime/CompositionMode.lean",
              "tests/framework/KernelDeps": f.ROOT / "tests/framework/KernelDeps.lean"}
    if arm == "lazy":
        inputs["PrefixPlan"] = f.HERE / "PrefixPlan.lean"
    recorded = {}
    for module, source in inputs.items():
        name = module + ".olean"
        obj = support / name
        f.require((support / (module + ".inputs")).read_text().split() == [f.digest(source), f.digest(obj)],
                  "stale support " + module)
        put(out / name, obj.read_bytes())
        recorded[module] = dict(source=f.digest(source), path=str(obj), object=f.digest(out / name))
    return recorded


def run(args, gen):
    out = args.out.resolve()
    f.require(not out.is_relative_to(f.ROOT), "use an external output directory")
    recipe, src = f.fixture(gen, args.axis, args.n, args.arm)
    f.require(f.encode(f.catalog(gen)) == args.catalog.read_bytes(), "changed launch inputs")
    out.mkdir()
    for name, text in src.items():
        put(out / name, text.encode())
    support = isolate(args.support.resolve(), out, args.arm)
    toolchain = (f.ROOT / "lean-toolchain").read_text().strip()
    lean = Path.home() / ".elan/toolchains" / toolchain.replace("/", "--").replace(":", "---") / "bin/lean"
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
                   wrongResultRejected=True, wrongOrderRejected=True, missingRootRejected=True,
                   acceptance=False, replay=False)
    put(out / "summary.json", f.encode(summary))
    print(recipe["case"], recipe["arm"], "development checks passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalog", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("axis", choices=["prefix"])
    p.add_argument("n", type=int, choices=f.SIZES)
    p.add_argument("arm", choices=f.ARMS)
    p.add_argument("--support", type=Path, required=True)
    run(p.parse_args(), f.setup())
