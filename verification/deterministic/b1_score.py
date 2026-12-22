"""Bind the first public attempt to a reviewed score and the next job. No launcher."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as c
from transfer import public_score as score

ROOT = score.snapshot.ROOT
SELF = "verification/deterministic/b1_score.py"
PHASE = "verification/deterministic/development/phases.py"
SCHEMA = "theseus.b1-score/1"
SEALS = ("engine-freeze", "contract-seal", "client-seal", "transfer-publication")
AUTO, SCORE, NEXT = "automatic", "public-score", "selection"
need, key, same = c.need, c.key, score.d.same


def direct(root):
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(ROOT)
         and not any(x in str(root) for x in ":\n\r\\"), "external supervisor root")


def raw(path):
    need(path == path.resolve(strict=True) and path.is_file() and path.stat().st_nlink == 1,
         "indirect file " + str(path))
    return score.d.digest(path)


def jobs(root, src, reservations):
    """Only these two jobs are proposed. No publication or trial digest belongs in argv."""
    direct(root)
    for f in (SELF, PHASE, "lean-toolchain", "verification/deterministic/transfer/public_score.py"):
        same(raw(ROOT / f), src["files"][f]["sha256"], "score input " + f)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).resolve(strict=True)
    name = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    env = dict(HOME=str(Path.home()), ELAN_HOME=str(elan), PATH=f"{elan}/toolchains/{name}/bin:/usr/bin:/bin",
               LANG="C.UTF-8", LC_ALL="C.UTF-8", TZ="UTC", LEAN_NUM_THREADS="1")
    commands = [(AUTO, [PHASE, "run", "12", "finite-open", str(root / AUTO / "trial")]),
                (SCORE, [SELF, "observe", str(root)])]
    return [dict(job, output=name, env=env, argv=[sys.executable, "-IB", *args])
            for job, (name, args) in zip(reservations, commands, strict=True)]


def propose(release, snapshot, scope, pin, root):
    spec = c.reservations(release, snapshot, scope, pin)
    source = c.read(snapshot, c.read(scope, pin)["snapshot"])["source"]
    auto, = spec["series"][AUTO]
    by_key = {j["keys"][0]: j for j in spec["jobs"]}
    need(all(not os.path.lexists(root / k) for k in (*SEALS, AUTO, SCORE)), "reused outputs")
    return jobs(root, source, [by_key[auto], by_key[SCORE]])


def approved(release, snapshot, plan, review, pin, root):
    routes = dict(c.check(release, snapshot, plan, review, pin)["final"])
    lock = c.read(review, pin)
    roster = c.read(snapshot, lock["snapshot"])
    _, matrix, panel = c.policies()
    slots, _ = c.inventory(matrix, panel, lock["decisions"])
    auto, = [k for k, s in slots.items() if s["row"] == AUTO]
    same([slots[auto][f] for f in ("case", "arm", "input", "lane", "protocol")],
         ["stack", "unassisted", "specification-only", "sealed", "first"], "public reservation")
    ordered = [*SEALS, auto, SCORE, NEXT]
    wave = 0
    for k in ordered:
        r = routes[k]
        need(r["kind"] == "driver" and r["ordinal"] == 0 and r["wave"] > wave, "barrier " + k)
        if k in SEALS:
            same(r["output"], k, "seal directory")
        wave = r["wave"]
    reviewed = c.read(plan, lock["plan"])
    reservations = [{f: job[f] for f in ("keys", "lane", "revision", "policy", "condition")}
                    for stage in reviewed["stages"] for job in stage["jobs"]
                    if job["keys"] in ([auto], [SCORE])]
    for k, job in zip([auto, SCORE], jobs(root, roster["source"], reservations), strict=True):
        same([job["keys"], routes[k]["output"], routes[k]["command"]],
             [[k], job["output"], key(job)], "reviewed route " + k)
    revision = score.lock.revision(roster)
    same(revision["planSha256"], lock["snapshot"], "canonical B1 plan")
    return revision, auto, {k: routes[k] for k in ordered}


def inputs(root, publication=None):
    direct(root)
    lock = score.external(root / SEALS[0] / "lock.json")
    prefix = score.external(root / SEALS[-1] / "prefix.json")
    events = prefix["events"]
    need(type(events) is list and len(events) == 3, "publication prefix only")
    same(prefix["policy"]["lock"], lock["lock"], "engine commitment")
    if publication is not None:
        same(key(events[-1]), publication, "witnessed publication")
    return lock, prefix


def observe(root, lock, prefix):
    """Propose the fourth event. Only check() uses independent pins."""
    return score.receipt(root / AUTO / "trial", lock, key(lock["lock"]), key(prefix["policy"]),
                         key(prefix["events"][-1]), prefix)


def trial(root, report, first_pin, revision, auto):
    first = report["first"]
    same(first["case"], "finite-open", "public proof case")
    same(first["revision"], revision, "B1 revision")
    same([auto["context"], auto["firstClose"]], [first["context"], first["firstClose"]],
         "supervised first checkpoint")
    same(key(first), first_pin, "first score pin")
    kind = first["disposition"]
    need(kind in ("ok", "failed") and report["requestedFreshReplay"] is False, "unsealed attempt")
    same([report["attempts"], report["head"]], [[kind], first["firstClose"]], "first attempt only")
    status = "recorded" if kind == "ok" else "miss"
    event = dict(kind=SCORE, previous=first["publication"], evidence=first_pin,
                 data=dict(engine=first["engine"], stack=status))
    same(report["event"], event, "first disposition")
    folder = root / AUTO
    out = folder / "trial"
    begin, close = [score.d.read(out / "events" / f"{n:08d}.json") for n in range(2)]
    same(key(score.d.read(out / "manifest.json")), first["context"], "trial context")
    same([begin["prev"], close["prev"], key(close), close["kind"]],
         [first["context"], key(begin), first["firstClose"], kind], "public checkpoint")
    need(auto["utcStartNs"] <= begin["time_ns"] <= close["time_ns"] <= auto["utcEndNs"],
         "journal outside sealed attempt")
    index = out / "index.json"
    if kind == "ok":
        data = dict(phase=12, job="finite-open", credit=False, result=score.d.read(index))
        record, = data["result"]["rows"]
        elapsed = record["elapsed_s"]
        need(type(elapsed) in (int, float) and 0 < elapsed * 1e9 <= auto["endNs"] - auto["startNs"],
             "impossible stack duration")
        same(auto["exit"], 0, "stack exit")
        same(auto["index"], raw(index), "stack index")
        need((folder / "stdout").read_bytes() == (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
             and (folder / "stderr").read_bytes() == b"", "stack streams")
    else:
        need(auto["exit"] != 0 and auto["index"] is None and not os.path.lexists(index)
             and (folder / "stderr").stat().st_size > 0, "missing failure")
    return event


def check(release, snapshot, plan, review, pin, root, observation, publication, first):
    """Validate supervisor bindings. Read no selection file and execute no submitted argv."""
    revision, auto, routes = approved(release, snapshot, plan, review, pin, root)
    for token in (observation, publication, first):
        score.s.pin(token)
    lock, prefix = inputs(root, publication)
    same(lock["revision"], revision, "engine revision")
    need(first not in {e["evidence"] for e in prefix["events"]}, "repeated public evidence")
    receipt = root / SCORE / "receipt.json"
    outer = score.external(receipt)
    same(raw(receipt), observation, "score observation")
    before = outer["before"]
    same(sorted(before), sorted([*SEALS, auto]), "prerequisite set")
    previous = utc = 0
    for k in (*SEALS, auto, SCORE):
        folder = root / routes[k]["output"]
        if k in (auto, SCORE):
            files = ["receipt.json", "stderr", "stdout"] + (["trial"] if k == auto else [])
            same(sorted(p.name for p in folder.iterdir()), files, "outer files " + k)
        path = folder / "receipt.json"
        row = score.external(path)
        lo, hi, a, b, code = [row[f] for f in ("startNs", "endNs", "utcStartNs", "utcEndNs", "exit")]
        need(all(type(x) is int for x in (lo, hi, a, b, code)) and previous <= lo
             and 0 < lo < hi and 0 < a < b and utc <= a, "interval " + k)
        previous, utc = hi, b
        summary = dict(command=routes[k]["command"], startNs=lo, endNs=hi, exit=code)
        if k != SCORE:
            same(before[k], dict(**summary, sha256=raw(path)), "predecessor " + k)
        need(k == auto or code == 0, "failed gate " + k)
        base = dict(**summary, schema=SCHEMA, review=pin, cwd=str(ROOT), utcStartNs=a, utcEndNs=b,
                    stdout=raw(folder / "stdout"), stderr=raw(folder / "stderr"))
        if k == SEALS[0]:
            extra = dict(lock=raw(folder / "lock.json"), commitment=key(lock["lock"]))
        elif k in SEALS:
            item = prefix["events"][SEALS.index(k)-1]
            same(item["evidence"], raw(path), "seal evidence " + k)
            extra = dict(seal={f: item[f] for f in ("kind", "previous", "data")})
        elif k == auto:
            attempt = row
            extra = dict(publication=publication, manifest=raw(folder / "trial/manifest.json"),
                         context=row["context"], firstClose=row["firstClose"], index=row["index"])
        else:
            extra = dict(before=before)
        same(row, dict(**base, **extra), "supervisor receipt " + k)
    report = observe(root, lock, prefix)
    event = trial(root, report, first, revision, attempt)
    same(event["previous"], publication, "public score predecessor")
    need((root / SCORE / "stdout").read_bytes() == score.snapshot.encoded(report)
         and (root / SCORE / "stderr").read_bytes() == b"", "score streams")
    same(raw(receipt), observation, "score receipt during check")
    return dict(schema=SCHEMA, status="public-prerequisite", review=pin, observation=observation,
                event=event, head=report["head"], selectionCommand=routes[NEXT]["command"],
                afterNs=previous, utcAfterNs=utc, transferCredit=0, inputClass=None, acceptance=False)


def require_dependency(binding, header):
    """The supervisor checks this selection header before allowing any material to be opened."""
    a, b = header["startNs"], header["utcStartNs"]
    need(type(a) is type(b) is int and a >= binding["afterNs"] and b >= binding["utcAfterNs"],
         "premature selection")
    same(header, dict(command=binding["selectionCommand"], review=binding["review"], startNs=a,
                      utcStartNs=b, prerequisite=key(binding), previous=key(binding["event"])),
         "selection handoff")


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == ROOT
         and Path(__file__).absolute() == ROOT / SELF, "use python3 -IB at repository root")
    for module, name in [(score, "transfer/public_score.py"), (score.phases, "development/phases.py"),
                         (score.d, "development/driver.py"), (c, "b1_coverage.py"), (c.order, "b1_order.py")]:
        need(Path(module.__file__).absolute() == ROOT / c.BASE / name, "wrong reader " + name)
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    sub = p.add_subparsers(dest="action", required=True)
    for name, args in (("jobs", "release snapshot scope root"), ("observe", "root"),
                       ("check", "release snapshot plan review root")):
        q = sub.add_parser(name, allow_abbrev=False)
        for arg in args.split():
            q.add_argument(arg, type=Path)
        if name != "observe":
            q.add_argument("--pin", required=True)
        if name == "check":
            for arg in ("observation", "publication", "first"):
                q.add_argument("--" + arg, required=True)
    opts = vars(p.parse_args())
    mode = opts.pop("action")
    if mode == "observe":
        result = observe(opts["root"], *inputs(opts["root"]))
    else:
        result = (check if mode == "check" else propose)(**opts)
    sys.stdout.buffer.write(score.snapshot.encoded(result))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, AttributeError, IndexError, RecursionError,
            subprocess.SubprocessError) as exc:
        sys.exit(f"public score rejected: {exc}")
