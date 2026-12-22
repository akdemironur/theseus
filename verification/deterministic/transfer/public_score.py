"""Read-only receipt for the first public finite-open attempt. No transfer verdict."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lock

s, snapshot = lock.selection, lock.snapshot
sys.path.insert(0, str(snapshot.ROOT / "verification/deterministic/development"))
import phases

d, require, CASE = phases.driver, s.require, "finite-open"
SCHEMA = "theseus.transfer.public-score/1"

# The standalone planner and projection adapters are implementation inputs
# even when installed from the public example directories.
FRAMEWORK = ("Finite FiniteAPI FiniteClient FiniteLink FiniteMode FiniteOutcome "
             "FiniteSequence FiniteWitness PublicEntry").split()
STACK_ROOTS = ("tests/framework/finite/", "tests/framework/finite-open/",
               "tests/framework/finite-hidden/", "tests/framework/finite-rows/")
ENGINE = {
    **{"Theseus.Framework." + n: "Theseus/Framework/" + n + ".lean" for n in FRAMEWORK},
    **{n: "tests/framework/finite-open/" + n + ".lean"
       for n in ("ParametricClient", "EntryLink", "ProjectEntry")},
    **{n: "tests/framework/finite-hidden/" + n + ".lean"
       for n in ("HiddenTable", "HiddenClient", "HiddenInstall", "HiddenSequences")},
}


def scope(plan, files, engine):
    """The public driver's revision is a source-map digest, not a Git commit."""
    require(plan["selection"] == [CASE] and set(plan["cases"]) == {CASE}, "not isolated finite-open")
    case = plan["cases"][CASE]
    require(case["root"] == "LinkedRows" and case["order"] and case["order"][-1] == "LinkedRows"
            and set(phases.stack.GROUP) <= set(case["order"]), "incomplete open stack")
    require(plan["revision"] == d.key(plan["files"]), "stack revision")
    for path, sha in plan["files"].items():
        require(path in files and sha == files[path]["sha256"], "stack Git input " + path)
    # Keep the existing coverage of any further ordered Finite modules. Bind
    # names individually so that swapped paths cannot pass a set comparison.
    required = ENGINE | {n: n.replace(".", "/") + ".lean" for n in case["order"]
                         if n.startswith("Theseus.Framework.Finite")}
    reviewed = set(engine["files"])
    for name, path in required.items():
        node = case["graph"].get(name, {})
        base = "." if name.startswith("Theseus.") else path.rsplit("/", 1)[0]
        require(case["order"].count(name) == 1 and node.get("compile") is True
                and node.get("path") == path and node.get("base") == base
                and path in plan["files"] and path in reviewed, "engine scope " + name)
    # The stack-specific proof, contracts, controls and translations can be
    # reviewed as evidence. None of them define the shared implementation.
    examples = {p for p in reviewed if p.startswith(STACK_ROOTS)} - set(required.values())
    require(not examples, "stack example in engine files " + str(sorted(examples)))


def attempts(out, plan):
    """Check the exact one-job stream including all unsuccessful predecessors."""
    identity = d.key(dict(context=d.key(plan), case=CASE, stage=d.key(plan["cases"][CASE])))
    names = sorted(p.name for p in (out / "events").iterdir())
    require(names and len(names) % 2 == 0 and names == [f"{j:08d}.json" for j in range(len(names))],
            "incomplete public journal")
    kinds = []
    for j, name in enumerate(names):
        event = d.read(out / "events" / name)
        kind, data = event["kind"], event["data"]
        expected = dict(name=CASE, index=j // 2, identity=identity)
        if j % 2 == 0:
            require(kind == "begin" and "ok" not in kinds, "unexpected public attempt")
            d.same(data, expected, "public begin")
            continue
        require(kind in ("failed", "interrupted", "ok"), "public exit")
        d.same(data, dict(expected, result=data["result"], seal=data["seal"]), "public finish")
        if kind == "failed":
            s.exact(data["result"], "type error", "failure")
            require(all(type(x) is str for x in data["result"].values()), "failure record")
        elif kind == "interrupted":
            d.same(data["result"], {"reason": "no committed exit"}, "interruption")
        kinds.append(kind)
        if j == 1:
            first = d.key(event)

    # Journal rechecks the chain and each failure snapshot. A successful
    # receipt additionally requires the exact worker stages and published index.
    journal = d.Journal(out, plan, d.Snapshot, writing=False)
    require(journal.counts == {CASE: len(kinds)} and journal.seq == len(names), "trial inventory")
    index = out / "index.json"
    if kinds[-1] == "ok":
        trial, result = journal.valid[CASE]
        require(trial.index == len(kinds)-1 and type(result["result"]) is dict, "winning attempt")
        # Under a read-only Journal lookup either returns this dict or raises.
        # No cache miss is executable.
        row = d.job(journal, CASE, plan, argparse.Namespace(**plan["limits"]))
        journal.check_complete()
        d.same(d.read(index), d.index(plan, journal, [row]), "published stack index")
        actual = result["result"]
        require(actual["stack"]["rows"] == 36 and len(actual["stack"]["calls"]) == 9,
                "missing stack inspection")
        for stage in actual["stages"]:
            require(type(stage["status"]) is int and stage["status"] == 0
                    and type(stage["wall_s"]) in (int, float) and stage["wall_s"] > 0
                    and type(stage["peak_kib"]) is int and stage["peak_kib"] > 0
                    and "limit" not in stage, "invalid public stage")
    allowed = {"lock", "manifest.json", "events", "jobs"}
    if kinds[-1] == "ok":
        allowed.add("index.json")
    require({p.name for p in out.iterdir()} == allowed, "stack inventory")
    return kinds, first, journal.head


def receipt(out, review, lock_pin, policy_pin, publication_pin, prefix):
    """Compute the selection event after publication, before any candidate access."""
    s.pin(policy_pin)
    s.pin(publication_pin)
    s.validate_publication(prefix, policy_pin, publication_pin, lock_pin)
    verified = lock.check(review, lock_pin)
    git = snapshot.roster(False)
    d.same(lock.revision(git), verified["revision"], "public Git plan")
    name = lock.TRANSFER + "public_score.py"
    reader = git["source"]["files"].get(name)
    require(reader and sha256(snapshot.regular(snapshot.ROOT / name, reader["bytes"])[0]).hexdigest()
            == reader["sha256"], "public-score reader")
    require(out.is_absolute() and out == out.resolve() and out.is_dir()
            and not out.is_relative_to(snapshot.ROOT), "direct external stack directory")
    with d.lock(out / "lock"), phases.register(CASE):
        saved = d.read(out / "manifest.json")
        fresh = saved["limits"]["fresh"]
        require(type(fresh) is bool, "fresh mode")
        plan = d.context([CASE], fresh, out)
        d.same(saved, plan, "stack context")
        scope(plan, git["source"]["files"], review["roles"]["engine"])
        kinds, first, head = attempts(out, plan)
    engine = review["lock"]["engine"]
    # The first close covers the begin, context, result and job tree.
    # Its receipt stays identical if a failed job later succeeds on resume.
    record = dict(schema=SCHEMA, policy=policy_pin, publication=publication_pin,
                  lock=lock_pin, engine=engine, revision=verified["revision"],
                  case=CASE, context=d.key(plan), firstClose=first, disposition=kinds[0])
    data = dict(engine=engine, stack="recorded" if kinds[0] == "ok" else "miss")
    event = dict(kind="public-score", previous=publication_pin, evidence=s.digest(record), data=data)
    return dict(scope="public-development-only", event=event, first=record, attempts=kinds,
                head=head, requestedFreshReplay=fresh, inputClass=None, transferCredit=0)


def check(out, review, doc, lock_pin, policy_pin, journal_pin, first_pin):
    """Require an independent pin captured at the original public attempt."""
    s.pin(first_pin)
    s.validate(doc, policy_pin, journal_pin, lock_pin)
    publication, score = doc["events"][2:4]
    prefix = dict(policy=doc["policy"], events=doc["events"][:3])
    result = receipt(out, review, lock_pin, policy_pin, s.digest(publication), prefix)
    expected = result["event"]
    require(expected["evidence"] == first_pin, "changed first public receipt")
    d.same(score["data"], expected["data"], "first public disposition")
    d.same(score, expected, "public-score receipt")
    return result


def external(path):
    require(path.is_absolute() and path == path.resolve() and not path.is_relative_to(snapshot.ROOT)
            and path.lstat().st_nlink == 1, "direct external metadata")
    return s.read(path)


def main():
    require(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == snapshot.ROOT and
            Path(__file__).absolute() == snapshot.ROOT / lock.TRANSFER / "public_score.py",
            "use python3 -IB at the project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("receipt", "check"):
        p = modes.add_parser(mode, allow_abbrev=False)
        p.add_argument("out", type=Path)
        p.add_argument("review", type=Path)
        p.add_argument("--lock-sha256", required=True)
        p.add_argument("--policy-sha256", required=True)
        if mode == "receipt":
            p.add_argument("prefix", type=Path)
            p.add_argument("--publication-sha256", required=True)
        else:
            p.add_argument("journal", type=Path)
            p.add_argument("--journal-sha256", required=True)
            p.add_argument("--first-sha256", required=True)
    args = parser.parse_args()
    review = external(args.review)
    if args.mode == "receipt":
        report = receipt(args.out, review, args.lock_sha256, args.policy_sha256, args.publication_sha256,
                         external(args.prefix))
    else:
        report = check(args.out, review, external(args.journal), args.lock_sha256, args.policy_sha256,
                       args.journal_sha256, args.first_sha256)
    sys.stdout.buffer.write(snapshot.encoded(report))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, IndexError, TypeError, AttributeError, OSError,
            RecursionError, subprocess.SubprocessError) as exc:
        sys.exit(f"Public score rejected: {exc}")
