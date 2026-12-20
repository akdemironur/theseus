"""Reproduce the second selection without reducing the denominator after a failure."""
import json
import re

import framework_accept_history as H
import framework_accept_round1 as R
import framework_paired_clients as paired
import framework_transfer_report as report
import framework_transfer_repair as fix
from framework_accept_history import check, digest, read, same

ROUND = report.ROUND
INITIAL = "0b9445fcae517a3cf1bfb3c7a530b6d824c38dde0379c8fda4dd1c481e8551b4"
SELECTION = "d8ac1edcf6af9faac17afba65789021ef62a08fb3068b5d22e35576d4751c54c"
STAGES = ("v2-transfer", "v2-nested")
RESULTS = {
    "recheck": "6e96d5bebd33d6144f30e054dce88684b9735008c4267a093d135e763a8edbda",
    "assisted": "c2c53dbfef36974c3f1218136337a450fce10457b9bdc2f0e674f241a2ba45ab",
}
RERUN = {"v3-round2-recheck": "recheck", "v3-round2-assisted": "assisted"}
CURRENT_STAGES = ("v3-nested", "v3-fresh-paired", *RERUN)
REPLAYS = [f"{ROUND}/{n}.py" for n in ("paired_regression", "prior")]
READERS = [*REPLAYS, "fuzz/examples/transfer2.rs", f"{ROUND}/selection.json", f"{ROUND}/initial.json",
           f"{ROUND}/initial-results.json", f"{ROUND}/draws.json"]
READERS += [f"{ROUND}/{s}.py" for s in ("inputs", "attempt", "predictions", "streams", "generators")]
READERS.extend([*paired.INPUTS, "tests/framework_paired_clients.py"])
READERS.extend(["scripts/framework_transfer_repair.py", "tests/framework_transfer_repair.py",
                f"{ROUND}/assisted.json", *(f"{ROUND}/{k}-results.json" for k in RESULTS)])
# The paired-case reader obtains headers, model declarations and prose
# directly from the trusted sources. Pin the entire input set up front.
READERS += [f"{ROUND}/{path}" for path in ("paired/pricing.hpp", "paired/spec.md",
            "array/band_latch.hpp", "array/Contract.lean", "lifetime/deposit.hpp", "lifetime/Contract.lean")]
DISCOVERED = (f"{ROUND}/*/oracle.py", f"{ROUND}/providers/**/*")
GENERATED = {
    "array": dict(replayed=6, boundaries=2, candidates=69, sources=8, shapes=8),
    "dynamic": dict(replayed=6, boundaries=2, candidates=66, sources=8, shapes=8),
    "lifetime": dict(replayed=6, boundaries=2, candidates=65, sources=8, shapes=7),
    "paired": dict(replayed=6, boundaries=2, candidates=65, sources=8, shapes=6),
}
PY = ("python3", "-B")
READER = "scripts/framework_transfer_report.py"


def generators(work, gen, replay, *, inventory=GENERATED, point="83712509:5"):
    # Cargo progress and the report share one transcript.
    same(json.loads(gen.read_text().splitlines()[-1]), inventory, "transfer generator inventory")
    row = work / "source/PairedStream29"
    prediction = read(row / "prediction.json")
    source = (row / "PairedStream29.cpp").read_text()
    selection = prediction.pop("selection")
    same([selection["family"], selection["point"], prediction.pop("eligible")],
         ["paired", point, True], "selection replay")
    body = source + json.dumps(prediction, sort_keys=True) + "\n"
    log = replay.read_text()
    check(log.endswith(body) and log.count(source) == 1, "changed generator replay")
    return dict(generator=inventory, replay=selection)


def joined(work, source, cli, published):
    same(digest(published), INITIAL, "second published report")
    same(digest(source / ROUND / "selection.json"), SELECTION, "second source selection")
    data = report.validate_first(source, cli, work)
    same(read(work / "combined.json"), data, "second report")
    same(report.comparable(read(published)), report.comparable(data), "second selection outcomes")
    return data


def transfer(c):
    return initial_pass(c, ROUND, "v2-build", 5, generators, joined)


def initial_pass(c, folder, build, count, check_draws, check_result, *, version_args=()):
    # Run the scripts bundled with the corresponding frozen trial.
    # Each revision also gets an independent re-read by the current driver.
    work = c.out
    source = c.src
    published = source / folder / "initial-results.json"
    tests = c.call(*PY, "tests/framework_transfer_report.py")
    check(re.search(rf"^Ran {count} tests in [0-9.]+s\s+OK\s*\Z", tests.read_text(), re.M),
          "missing transfer report controls")
    gen = c.call(*PY, f"{folder}/generators.py")
    replay = c.call(*PY, f"{folder}/generators.py", "--replay", "paired", "5")
    c.call(*PY, f"{folder}/inputs.py", work)
    c.call(*PY, f"{folder}/attempt.py", work)
    draws = check_draws(work, gen, replay)
    proofs = [c.call(*PY, R.METER, op, work / "attempt", work / "first") for op in ("run", "check")]
    native = [c.call(*PY, f"{H.ROUND}/observations.py", op, work / "frozen", work / "observations")
              for op in ("run", "check")]
    for flags in ([], ["--check"]):
        c.call(*PY, READER, work, work / "combined.json", *version_args, "--compare", published, *flags)
    data = check_result(work, source, c.done[build] / "theseus", published)
    proof = read(work / "first/summary.json")
    R.stdout(proofs, proof)
    R.stdout(native, read(work / "observations/summary.json"))
    return dict(**draws, outcomes=proof["outcomes"], groups=proof["groups"],
                open_callers=data["summary"]["open"], automatic=data["summary"]["automatic"],
                complete=data["summary"]["complete"], billing=data["billing"],
                observations=data["observations"], combined=digest(work / "combined.json"))


def verify_nested(attempt, pairs, prior, repaired, source, cli):
    modules = H.load_readers(H.PROJECT, [f"{ROUND}/streams.py", *REPLAYS])
    engine = H.engine(source, cli)
    rows = modules["paired_regression"].replay(attempt, pairs, False, repaired, src=source, engine=engine)
    example = modules["prior"].replay(prior, False, repaired, src=source, engine=engine)
    same({k: len(v) for k, v in rows["results"].items()}, dict(original=3, typed=2, reduced=3),
         "nested return cases")
    check(len(example["units"]) == 5 and sum(len(v["units"]) for group in rows["results"].values()
                                             for v in group.values()) == 40, "nested groups")
    return dict(repaired=repaired, groups=45, paired=digest(pairs / "summary.json"),
                prior=digest(prior / "summary.json"))


def nested(c, repaired):
    old = c.done["v2-transfer"] / "attempt"
    cli = c.done["current-build" if repaired else "v2-build"] / "theseus"
    current = c.done["current-build"].parent / "current"
    controls = c.call(*PY, current / ROUND / "test_paired_regression.py")
    check(re.search(r"^Ran 2 tests in [0-9.]+s\s+OK\s*\Z", controls.read_text(), re.M),
          "missing nested controls")
    flags = ["--repaired"] if repaired else []
    pairs, prior = c.out / "pairs", c.out / "prior"
    for script, params in zip(REPLAYS, [[old, pairs], [prior]], strict=True):
        for op in ("run", "check"):
            c.call(*PY, current / script, op, *params, *flags,
                   THESEUS_PROJECT=c.src)
    return verify_nested(old, pairs, prior, repaired, c.src, cli)


def fresh_paired(c):
    path = c.out / "fresh"
    logs = [c.call(*PY, "scripts/framework_paired_clients.py", op, path) for op in ("run", "check")]
    tests = c.call(*PY, "tests/framework_paired_clients.py", path)
    check(re.search(r"^Ran 7 tests in [0-9.]+s\s+OK\s*\Z", tests.read_text(), re.M),
          "missing paired evidence controls")
    report = paired.check(path, c.src, c.done["current-build"] / "theseus")
    for log in logs:
        same(json.loads(log.read_text().splitlines()[-1]), report, "paired post-repair validation")
    return dict(**report, summary=digest(path / "summary.json"))


def rerun(c, mode):
    check(mode in fix.STATUSES, "unknown trial")
    old = c.done["v2-transfer"]
    work, src = c.out, c.src
    observed = c.mkdir("observed")
    published = src / ROUND / f"{mode}-results.json"
    same(digest(published), RESULTS[mode], "second published rerun")
    R.inherit(old, work, not c.replay)
    controls = c.call(*PY, "tests/framework_transfer_repair.py")
    check(re.search(r"^Ran 2 tests in [0-9.]+s\s+OK\s*\Z", controls.read_text(), re.M),
          "missing second replay controls")
    c.call(*PY, R.METER, "freeze", work / "frozen/sources", observed / "frozen")
    plan, flags = work / "attempt", ["--recheck", work / "first"]
    if mode == "assisted":
        c.call(*PY, f"{ROUND}/assist.py", work)
        plan, flags = work / "assisted-attempt", ["--complete"]
    proofs = [c.call(*PY, R.METER, op, plan, work / mode, *flags) for op in ("run", "check")]
    native = [c.call(*PY, f"{H.ROUND}/observations.py", op, observed / "frozen", observed / "observations")
              for op in ("run", "check")]
    result = work / "result.json"
    for option in ([], ["--check"]):
        c.call(*PY, "scripts/framework_transfer_repair.py", mode, work, result, "--compare", published, *option)
    data = fix.validate(work, src, c.done["current-build"] / "theseus", mode)
    same(read(result), data, "rerun report")
    same(report.comparable(read(published)), report.comparable(data), "published outcomes")
    proof = read(work / mode / "summary.json")
    R.stdout(proofs, proof)
    R.stdout(native, read(observed / "observations/summary.json"))
    return dict(mode=mode, receipt=R.receipt(old / "first"), roles=proof["roles"],
                outcomes=proof["outcomes"], open_callers=data["summary"]["open"],
                complete=proof["complete"], automatic=proof["automatic_clients"],
                observations=data["observations"], billing=data["billing"], result=digest(result))
