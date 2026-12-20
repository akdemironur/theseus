"""Two supplemental reverse_slices comparisons on the verified serial B0 export."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import baseline as b
from predecessor import canonical, digest, key, lock, read, require, same, supervise

CASES = {"reverse_slices-8": dict(EPHYRA_SEED="20261218", EPHYRA_TESTS="8"),
         "reverse_slices-replay": dict(EPHYRA_REPLAY="20261218:0", EPHYRA_TESTS="0")}
PLAN = b.POLICY["preservation"]["supplement"]
same(PLAN, [dict(stage="reverse_slices-8", requires=["tables", "unrestricted-check"],
                 resource="serial", seed=20261218, tests=8),
            dict(stage="reverse_slices-replay", requires=["reverse_slices-8"],
                 resource="serial", point="20261218:0", tests=0)], "supplemental plan")
ARGV = ("cargo test --manifest-path fuzz/Cargo.toml --locked --test differential "
        "reverse_slices -- --exact --nocapture").split()
CONTROL = ("Synthetic identity reduction (2, [17, 42, 42, 6, -5], 1, false, false) "
           "-> (0, [0, -1], 0, false, false)")


def verified(src, root, audit, plan, hashes):
    state = read(root / "ledger.json")
    ctx = b.descriptor(state, hashes, plan, root, b.POLICY["launch"])
    rows = b.inventory(state, ctx, plan)
    proof = read(audit / "verified.json")
    receipt = read(audit / "attempt.json")
    expected = dict(command=["python3", "-B", b.DRIVER, "check", str(root)],
                    cwd=str(src), environment=b.env(), ledger=digest(root / "ledger.json"),
                    check_ns=receipt["check_ns"], exit=0, log=digest(audit / "check.log"))
    same(receipt, expected, "unrestricted check")
    same(proof["receipt"], expected, "baseline receipt")
    analysis = dict(proof["analysis"])
    n = len(rows["gates"])
    same((audit / "check.log").read_text().splitlines()[-3:],
         [f"Revalidated {n} previous stages, none counted as new runs.",
          f"Validated {n}/{n} implemented stages.", "Pending gates: none"], "check acknowledgement")
    for name in ("matched", "generated"):
        analysis[name] = digest(audit / (name + ".json"))
    b.compare(dict(rows, receipt=expected, analysis=analysis), proof)
    return state


def context(driver, src, root, audit, plan, hashes):
    state = verified(src, root, audit, plan, hashes)
    current = canonical(root / "current")
    stage, = (a for a in state["attempts"] if a["stage"] == "current-build" and a["status"] == "ok")
    build = canonical(root / stage["path"])
    tree = driver.Tree()
    same(b.git(current, "rev-parse", "HEAD"), state["revision"], "current revision")
    same(tree.snapshot(current, sources=True), state["sources"][0], "current sources")
    same(tree.snapshot(build), stage["seal"], "current-build files")
    cli = canonical(build / "theseus")
    for exe in (cli, canonical(current / ".lake/build/bin/theseus")):
        same(digest(exe), stage["result"]["cli_sha256"], "CLI")
        require(os.access(exe, os.X_OK), "non-executable CLI")
    same(driver.identity(current), state["machine"], "B0 machine or tools")
    return dict(schema=1, arm="B0", revision=state["revision"], cwd=str(current),
                cli=str(cli), cli_sha256=digest(cli), machine=state["machine"],
                ledger=digest(root / "ledger.json"), verified=digest(audit / "verified.json"),
                source=state["sources"][0], pins=state["pins"], driver=digest(HERE / "gates.py"),
                policy=key(b.POLICY), reader=digest(HERE.parent / "baseline.py"))


def results(text, label, versions):
    """Reconcile independent counters from the harness, Rust runner and Ephyra."""
    draws = int(CASES[label]["EPHYRA_TESTS"])
    generated = draws or 1
    total = 10 + generated  # six boundaries and two positive/negative control pairs
    marker = "test reverse_slices ... "
    require(text.count(marker) == 1 and text.count("test result:") == 1 and
            len(re.findall(r"^running \d+ tests?$", text, re.M)) == 1, "Rust test count")
    lines = [s for s in text.replace(marker, "").splitlines() if s.strip()]
    require("running 1 test" in lines, "wrong property selection")
    body = lines[lines.index("running 1 test")+1:]
    require(len(body) >= 9, "truncated test")
    same(body[:3], [*(f"{k}: {versions[k].splitlines()[0]}" for k in ("g++", "clang++-22")),
                    CONTROL], "compilers or control reduction")
    shape = re.fullmatch(rf"Reverse draws: {generated} distinct sources, (\d+) storage/call/extent combinations",
                         body[3])
    require(shape and 1 <= int(shape[1]) <= generated, "draws or shapes")
    require(re.fullmatch(rf"ephyra: ok, {draws} tests passed \({draws} distinct, 0 discarded\) "
                         r"in \d+\.\d ms, seed 20261218", body[4]), "Ephyra count or seed")
    same([s for s in body if s.startswith(("ephyra:", "Reverse draws:", "Synthetic identity",
                                           "  replay point", "  regressions:"))],
         [CONTROL, body[3], body[4]] + ([] if draws else ["  replay point 20261218:0 passed"]),
         "replay or regression count")
    exact = re.fullmatch(r"Lean exact outcome sets (\d+)", body[-4])
    require(exact and 6 <= int(exact[1]) <= total, "complete search count")
    cut = total - int(exact[1])
    same([s for s in body if s.startswith("Lean ")],
         ([f"Lean incomplete node searches {cut}"] if cut else []) + body[-4:-2], "search coverage")
    require(body[-3].startswith("Lean rule hits "), "missing rule hits")
    raw = body[-3].removeprefix("Lean rule hits ")
    hits = json.loads(raw)
    same(raw, json.dumps(hits, sort_keys=True), "trace encoding")
    require(hits.get("finish") == total and all(type(n) is int and n > 0 for n in hits.values()),
            "fixed trace count")
    require(body[-2] == "ok" and re.fullmatch(
        r"test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; 257 filtered out; "
        r"finished in \d+\.\d+s", body[-1]), "Rust completion")
    return dict(draws=draws, replay=CASES[label].get("EPHYRA_REPLAY"), fixed=10,
                shapes=int(shape[1]), finished=total, exact=int(exact[1]), incomplete=cut,
                native=total*4, transitions=sum(hits.values()))


def execute(driver, ctx, dest, label, writing):
    folder = dest / label
    record = dict(path=label, commands=[] if writing else read(folder / "commands.json"))
    step = driver.Step(dest, record, {"current-build": Path(ctx["cli"]).parent}, not writing)
    log = step.call(*ARGV, cwd=ctx["cwd"], CARGO_TARGET_DIR=folder / "target", **CASES[label])
    command, = record["commands"]
    require(command["started"] > 0 and command["wall_s"] > 0 and command["peak_kib"] > 0,
            "incomplete execution data")
    for directory in ("tmp", "target", "regressions-0"):
        require(canonical(folder / directory).is_dir(), "missing private directory")
    require(not list((folder / "regressions-0").iterdir()), "unexpected regressions")
    text = log.read_text()
    executable, = re.findall(r"^ +Running tests/differential\.rs \((.+)\)$", text, re.M)
    binary = canonical(Path(ctx["cwd"]) / executable)
    require(binary.is_relative_to(folder / "target") and binary.is_file() and
            binary.name.startswith("differential-") and os.access(binary, os.X_OK),
            "wrong Cargo executable")
    output = results(text, label, ctx["machine"]["versions"])
    order = list(CASES).index(label)
    gate = dict(PLAN[order], order=order)
    seal = driver.Tree().snapshot(folder)
    return dict(b.execution(ctx, gate, str(folder), [command], output, seal),
                result=output, log=digest(log), wall_s=command["wall_s"], peak_kib=command["peak_kib"])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("run", "check"))
    for name in ("source", "baseline", "audit", "out"):
        p.add_argument("--" + name, required=True, type=canonical)
    args = p.parse_args()
    src, root, audit, dest = args.source, args.baseline, args.audit, args.out
    writing = args.action == "run"
    reserved = [Path(b.POLICY[k]) for k in ("original", "successor", "reader", "infrastructure")]
    require(not any(dest.is_relative_to(path) for path in [src, root, audit, HERE.parents[2], *reserved]),
            "use a separate external output")
    require(not any(root.is_relative_to(path) for path in reserved), "serial A3 evidence required")
    with lock(root / "lock"):
        if writing:
            supervise()
        env = b.env()
        os.environ.clear()
        os.environ.update(env)
        plan, hashes = b.release(src)
        with TemporaryDirectory() as cache:
            sys.pycache_prefix = cache
            sys.path.insert(0, str(src / "scripts"))
            import framework_accept as driver
            require(driver.HERE == src, "wrong acceptance driver")
            ctx = context(driver, src, root, audit, plan, hashes)
            if writing:
                dest.mkdir()
                b.save(dest / "context.json", ctx)
            same(read(dest / "context.json"), ctx, "inputs")
            rows = [execute(driver, ctx, dest, label, writing) for label in CASES]
            b.unique(rows)
            if writing:
                same(b.release(src), (plan, hashes), "launch after run")
                same(context(driver, src, root, audit, plan, hashes), ctx, "B0 after run")
                b.save(dest / "report.json", rows)
            same(read(dest / "report.json"), rows, "supplemental gates")
            same(sorted(p.name for p in dest.iterdir()),
                 sorted([*CASES, "context.json", "report.json"]), "output inventory")
            print(json.dumps(rows, sort_keys=True))


if __name__ == "__main__":
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -I -B")
    main()
