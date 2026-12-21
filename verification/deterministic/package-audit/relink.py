"""Audit the fixed commuting edit and B proof reuse. No compilers are invoked.

Run from the checkout with python3 -I -B relink.py ORIGINAL_PROJECT ORIGINAL_OUTPUT
EDITED_PROJECT RELINKED_OUTPUT --portable PORTABLE. Also pass --rebuilt OUTPUT
to compare an independent full verification of the edited installation.
The previous build duration of the five omitted compile commands is reported
separately from revalidation and the rest of the build. It is not a speedup.
"""
import argparse
from collections import Counter
import difflib
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
from check import canonical, digest, need, read, regular, same

PATCH = c.HERE.parent / "edit-package" / "commute.patch"
EDIT = "examples/deterministic/a/accumulator.hpp"
PROVIDERS = ["OwnerDestroy", "Reset", "Replace", "OwnerTransfer", "OwnerProvider"]
REPLAY = "revalidateB"


def approved(portable, old):
    """Check all original inputs and compare the complete byte diff to the tracked edit."""
    source = {n: h for b in old.values() for n, h in b["files"]}
    c.exact(portable, source)
    patch = regular(PATCH).read_bytes()
    paths = [s.decode() for s in re.findall(rb"^--- a/(.+)$", patch, re.M)]
    changed = sorted(s for s in source if digest(portable / s) != source[s])
    same(changed, sorted(paths), "edited file set")
    need(EDIT in changed and len(changed) == 4, "wrong commuting edit")
    lines = []
    for path in paths:
        a, b = ("a/" + path).encode(), ("b/" + path).encode()
        lines.append(b"diff --git " + a + b" " + b + b"\n")
        before = regular(c.ROOT / path).read_bytes().splitlines(True)
        after = regular(portable / path).read_bytes().splitlines(True)
        lines.extend(difflib.diff_bytes(difflib.unified_diff, before, after, a, b))
    # The tracked patch removes the single space on blank context lines.
    need(b"".join(b"\n" if line == b" \n" else line for line in lines) == patch, "unapproved patch")
    edited = c.expectations("Both", portable)
    same(edited["B"], old["B"], "B bundle")
    return edited, changed


def artifact(module):
    return "proofs/" + module + ".olean"


def transition_claim(prior, previous):
    """Use the checked original five durations exactly once."""
    modules = [m for r, m, _ in c.units(c.recipe("B")) if r == "provider"]
    same(modules, PROVIDERS, "B providers")
    outputs, ms = [], 0
    for m in modules:
        record = previous["invocations"][m]
        same([record["role"], record["artifact"]], ["provider", artifact(m)], "reuse scope")
        outputs.append([m, record["sha256"]])
        ms += record["endMs"] - record["startMs"]
    need(ms > 0, "no prior provider cost")
    return dict(prior=str(prior), objects=outputs, avoidedMs=ms)


def replayed(stdout, names):
    need(Counter(stdout.splitlines()) == Counter("replaying " + m for m in names),
         "replay acknowledgements")


def identical(prior, out, path):
    a, b = regular(prior / path), regular(out / path)
    need(not a.samefile(b) and a.read_bytes() == b.read_bytes(), f"missing independent copy {path}")


def check_inventory(prior, out, previous, edited, files):
    """Preserve the complete verified layout except the explicit log substitution."""
    members = set(previous["inventory"])
    for m in PROVIDERS:
        for leaf in ("command.json", "status.json", "stdout", "stderr"):
            members.remove(f"logs/{m}/{leaf}")
            members.add(f"logs/{REPLAY}/{leaf}")
    members.add("reuse.json")
    c.exact(out, members)
    same(read(out / "inputs.json"), [edited[n] for n in c.GROUPS["Both"]], "relinked inputs")
    claims = read(out / "verified.json")
    same(claims, read(prior / "verified.json"), "relinked roots and controls")
    for rel, origin in files.items():
        same(digest(out / rel), digest(origin), "consumer source " + rel)
    for rel in members:
        if (rel not in files and not rel.startswith(("logs/", "native/", "proofs/", "witness/"))
                and rel not in ("reuse.json", "inputs.json")):
            same(digest(out / rel), previous["inventory"][rel], "unchanged verifier input " + rel)
    for m in PROVIDERS:
        identical(prior, out, artifact(m))
    return claims


def ordered(plans):
    """Replace just the five provider compiles, before the first provider of either library."""
    inserted = False
    for job in c.schedule(plans, False):
        role, name = job[:2]
        if role == "provider" and not inserted:
            inserted = True
            yield ("revalidation", REPLAY, "leanchecker", ["-v", *PROVIDERS], ["proofs", "native"], None)
        if name not in PROVIDERS:
            yield job
    need(inserted, "missing provider phase")


def command(out, roots, job):
    role, name, cmd, args, visible, path = job
    argv = list(args)
    if cmd == "lean":
        argv[4] = str(out / path)
    search = [*(out / d for d in visible), *roots]
    invocation = dict(cmd=cmd, args=argv, cwd=str(out), LEAN_PATH=":".join(map(str, search)))
    return invocation


def chronology(status, previous_end, sha, name):
    start, end = status["startMs"], status["endMs"]
    need(type(start) is type(end) is int and 0 < start <= end and start >= previous_end, f"order {name}")
    same(status, dict(startMs=start, endMs=end, elapsedMs=end-start, exit=0, sha256=sha), "status " + name)
    return end


def check_translation(prior, out, unit, path):
    """A changed input stamp by itself cannot demonstrate the edit."""
    before = c.native(prior / path, unit, prior)
    after = c.native(out / path, unit, out)
    same(after, before, "declaration table " + unit["mod"])
    def body(folder):
        return (folder / path).read_bytes().split(b" : Theseus.Program :=\n", 1)[1].split(b"\ndef ", 1)[0]
    changed = EDIT in unit["headers"]
    need((body(prior) != body(out)) == changed, f"unexpected translated body change for {path}")
    if not changed:
        identical(prior, out, path)
    return changed


def logs(prior, out, prefix, plans, previous):
    roots = c.search_roots(prefix)
    universe = {m for p in plans for m in c.module_list(p)}
    units = {t["mod"]: t for p in plans for t in p["translations"]}
    bmods = set(c.module_list(c.recipe("B")))
    changed, audit, jobs, costs, replay = [], {}, {}, Counter(), {}
    stop = previous["invocations"]["replay"]["endMs"]
    for job in ordered(plans):
        role, name, cmd, args, _, path = job
        loc = out / "logs" / name
        same(read(loc / "command.json"), command(out, roots, job), "invocation " + name)
        status = read(loc / "status.json")
        stop = chronology(status, stop, digest(out / path) if path else None, name)
        need(not regular(loc / "stderr").read_bytes(), "diagnostic " + name)
        text = regular(loc / "stdout").read_text()
        if cmd == "leanchecker":
            replayed(text, args[1:])
            replay[name] = args[1:]
        elif role in ("write", "check"):
            same(text, regular(prior / "logs" / name / "stdout").read_text(), "translation acknowledgement")
            if role == "check":
                unit = units[name.removeprefix("check-")]
                if check_translation(prior, out, unit, path):
                    changed.append(unit["mod"])
        else:
            with regular(out / path).open("rb") as stream:
                header = stream.read(16)
            need(header.startswith(b"olean") and header[7:].startswith(b"4.37.1\0"), "object " + name)
            source = regular(out / args[-1]).read_text()
            report = c.audit_text(name, source, text, universe)
            old = previous["audit"][name]
            same([n for n, _ in report["axioms"]], [n for n, _ in old["axioms"]], "reported roots " + name)
            if name == "PackageAudit":
                same(report["axioms"], old["axioms"], "root assumptions")
            if name in bmods:
                # B's inputs are rebuilt before revalidation. Its links, result,
                # witness and audit must also be fresh independent compilations.
                identical(prior, out, path)
            audit[name] = report
        jobs[name] = dict(role=role, status=status)
        costs[role] += status["elapsedMs"]
    same(sorted(jobs), sorted((set(previous["invocations"]) - set(PROVIDERS)) | {REPLAY}), "job set")
    same(changed, ["A", "ClientStepA", "ClientRefuseA", "AB", "ClientAB", "BA", "ClientBA"],
         "affected native inputs")
    return dict(invocations=jobs, totalChildMs=dict(costs), audit=audit, changedNative=changed,
                revalidated=replay[REPLAY], replay=replay["replay"])


def compare_rebuild(rebuild, out, prefix, current, expected, previous):
    need(rebuild not in (out, previous), "independent rebuild required")
    full = c.check_output(rebuild, prefix, *current, expected, False)
    for path in full["inventory"]:
        if not path.startswith("logs/"):
            identical(rebuild, out, path)
    return dict(directory=str(rebuild), coverage=full["coverage"], childMs=full["totalChildMs"],
                objects={m: full["invocations"][m]["sha256"] for m in full["modules"]})


def controls(out, expected, roots, plans):
    """Negative controls on data copies only."""
    tested = []
    def reject(name, f):
        try:
            f()
        except ValueError:
            tested.append(name)
            return
        raise ValueError("accepted mutation " + name)
    observed = read(out / "reuse.json")
    for label, kwargs in [
        ("prior", dict(prior=str(out))),
        ("wrong-order", dict(objects=expected["objects"][::-1])),
        ("missing-module", dict(objects=expected["objects"][1:])),
        ("stale-object", dict(objects=[[PROVIDERS[0], "0" * 64], *expected["objects"][1:]])),
        ("inflated-time", dict(avoidedMs=expected["avoidedMs"] + 1)),
    ]:
        reject(label, lambda: same(dict(observed, **kwargs), expected, "reuse"))
    replay = next(job for job in ordered(plans) if job[1] == REPLAY)
    allowed = command(out, roots, replay)
    actual = read(out / "logs" / REPLAY / "command.json")
    altered = dict(actual, LEAN_PATH=str(out / "witness") + ":" + actual["LEAN_PATH"])
    reject("visible-witness", lambda: same(altered, allowed, "invocation"))
    lines = regular(out / "logs" / REPLAY / "stdout").read_text().splitlines()
    reject("lost-replay", lambda: replayed("\n".join(lines[:-1]), PROVIDERS))
    reject("duplicate-replay", lambda: replayed("\n".join(lines + lines[:1]), PROVIDERS))
    first = next(job[1] for job in ordered(plans) if job[0] == "provider")
    after = read(out / "logs" / first / "status.json")["endMs"]
    status = read(out / "logs" / REPLAY / "status.json")
    reject("late-recheck", lambda: chronology(status, after, None, REPLAY))
    return tested


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("original_project", "original_output", "edited_project", "relinked_output"):
        parser.add_argument(name, type=canonical)
    parser.add_argument("--portable", type=canonical, required=True)
    parser.add_argument("--source", type=canonical, help="check a second copy of all edited package sources")
    parser.add_argument("--rebuilt", type=canonical)
    parser.add_argument("--prefix", type=canonical, default=c.default_prefix())
    args = parser.parse_args()
    prior, out = args.original_output, args.relinked_output
    old = c.expectations("Both")
    edited, changed = approved(args.portable, old)
    if args.source:
        same(approved(args.source, old), (edited, changed), "portable source copy")
    previous = c.installed(args.original_project, "Both", old)
    current = c.installed(args.edited_project, "Both", edited)
    same(current[2], previous[2], "source import graph")
    checked = c.check_output(prior, args.prefix, *previous, old, False)
    claims = check_inventory(prior, out, checked, edited, current[1])
    reuse = transition_claim(prior, checked)
    same(read(out / "reuse.json"), reuse, "authorized reuse")
    result = logs(prior, out, args.prefix, current[0], checked)
    report = dict(schema="theseus-package-relink-1", claims=claims, reuse=reuse, output=str(out),
                  patch=digest(PATCH), changedSources=changed, originalInventory=checked["inventory"],
                  newBodyCredits=0, imports=current[2], **result)
    report["controls"] = controls(out, reuse, c.search_roots(args.prefix), current[0])
    if args.rebuilt:
        report["rebuild"] = compare_rebuild(args.rebuilt, out, args.prefix, current, edited, prior)
    report["inventory"] = {str(p.relative_to(out)): digest(p) for p in out.rglob("*") if p.is_file()}
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        sys.exit(f"package relink audit failed: {exc}")
