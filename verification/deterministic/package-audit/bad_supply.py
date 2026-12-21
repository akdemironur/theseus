"""Read the rejected increment against the accepted, commuted package.

Only retained artifacts and the trusted local checkout are read. No commands
from the records are executed. The driver verdict is not an input.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import relink as r
from check import canonical, digest, need, read, regular, same

NATIVE = ["A", "AB", "ClientAB", "BA", "ClientBA"]
ISSUER = "tests/framework/Accumulator.lean"
SITES = "tests/framework/edited/BadSites.lean"
CONTRACT = "proofs/AccumulatorPublic.olean"
CLI = c.ROOT / ".lake/build/bin/theseus"
MISMATCH = r.EDIT + ":12:13"
FAILED = ["advance", "spec", "Witness.accepted", "Witness.refused"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
LOGS = ("command.json", "status.json", "stdout", "stderr")


def reference(edit):
    """Identify the supplying source and contract independently of the bad copy."""
    expected, _ = r.approved(edit / "source", c.expectations("Both"))
    plans, files, deps = c.installed(edit / "installed", "Both", expected)
    base = edit / "work"
    same(read(base / "inputs.json"), [expected[p["name"]] for p in plans], "relink packages")
    same(read(base / "verified.json"), [n for p in plans for n in p["roots"] + p["controls"]],
         "relink claims")
    for name, source in files.items():
        same(digest(base / name), digest(source), "relink source " + name)
    same([m for m in deps["Accumulator"] if not m.startswith("Theseus.")],
         ["A", "AccumulatorPublic"], "provider imports")
    return plans


def selection(plans):
    units = [t for p in plans for t in p["translations"] if t["mod"] in NATIVE]
    same([t["mod"] for t in units], NATIVE, "ordered native units")
    need(all(r.EDIT in t["headers"] for t in units), "missing header dependency")
    return units


def jobs(plans):
    """Derive the same compiler invocations as for the accepted body."""
    schedule = list(c.schedule(plans, False))
    selected = [job for job in schedule if job[0] in ("write", "check", "native") and
                Path(job[-1]).stem in NATIVE]
    yield from selected
    yield "replay", "nativeReplay", "leanchecker", ["-v", *NATIVE], ["native"], None
    yield next(job for job in schedule if job[1] == "Accumulator")
    obj = "controls/BadSites.olean"
    yield "control", "BadSites", "lean", ["-j1", "-R", "tests/framework/edited", "-o", obj, SITES], ["native"], obj
    yield "replay", "sitesReplay", "leanchecker", ["-v", "BadSites"], ["controls", "native"], None


def sources(base, out, units, schedule):
    inputs = {s for unit in units for s in c.inputs(unit)}
    copies = {ISSUER, CONTRACT, "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
    members = inputs | copies | {SITES, "input.json"}
    for _, name, _, _, _, artifact in schedule:
        members.update("logs/" + name + "/" + f for f in LOGS)
        if artifact and name != "Accumulator":
            members.add(artifact)
    if (out / "bad.json").exists():
        members.add("bad.json")  # inventory only
    c.exact(out, members)
    for path in sorted((copies | inputs) - {r.EDIT}):
        r.identical(base, out, path)
    r.identical(c.ROOT, out, SITES)
    original = regular(base / r.EDIT).read_bytes()
    old = b"value = 1 + value;"
    need(original.count(old) == 1, "single commuted increment required")
    need(regular(out / r.EDIT).read_bytes() == original.replace(old, b"value = 2 + value;"),
         "unexpected header delta")
    for unit in units:
        c.quoted({s: out / s for s in inputs}, unit)
    doc = dict(units=units, changed=digest(out / r.EDIT), issuer=digest(out / ISSUER), cli=digest(CLI))
    same(read(out / "input.json"), doc, "translation input")
    return doc


def native_delta(base, out, unit):
    mod = unit["mod"]
    path = "native/" + mod + ".lean"
    prior = regular(base / path).read_bytes()
    old = f"-- {r.EDIT} SHA256 {digest(base / r.EDIT)}".encode()
    new = f"-- {r.EDIT} SHA256 {digest(out / r.EDIT)}".encode()
    loc = f'atLoc := "{MISMATCH}" }}\n'.encode() + 36 * b" "
    need(prior.count(old) == prior.count(loc + b"1)") == 1, "wrong prior literal or stamp")
    expected = prior.replace(old, new).replace(loc + b"1)", loc + b"2)")
    need(regular(out / path).read_bytes() == expected, "unexpected native delta " + mod)
    signatures = c.native(base / path, unit, base)
    same(c.native(out / path, unit, out), signatures, "declaration drift " + mod)
    obj = "native/" + mod + ".olean"
    need(digest(base / obj) != digest(out / obj), "stale object " + mod)
    return dict(declarations=signatures, accepted=digest(base / path), rejected=digest(out / path))


def stage(folder, roots, job, last, *, failed=False):
    _, name, _, _, _, path = job
    loc = folder / "logs" / name
    same(read(loc / "command.json"), r.command(folder, roots, job), "command or visibility " + name)
    need(not regular(loc / "stderr").read_bytes(), "unexpected stderr " + name)
    status = read(loc / "status.json")
    start, end = status["startMs"], status["endMs"]
    need(type(start) is type(end) is int and 0 < start <= end and start >= last, "order " + name)
    sha = None
    if path and not failed:
        sha = digest(folder / path)
        if path.endswith(".olean"):
            header = regular(folder / path).read_bytes()[:16]
            need(header.startswith(b"olean") and header[7:].startswith(b"4.37.1\0"), "object " + name)
    same(status, dict(exit=int(failed), startMs=start, endMs=end, elapsedMs=end-start, sha256=sha),
         "status " + name)
    return status, regular(loc / "stdout").read_bytes().decode()


def ordinary(job, text):
    role, name, _, args, _, path = job
    if role == "replay":
        same(sorted(text.splitlines(keepends=True)), sorted("replaying " + m + "\n" for m in args[1:]),
             "replay acknowledgements")
    elif role in ("write", "check"):
        same(text, f"Checked {args[1]} as {args[4]} in {path}\n", "translation " + name)
    else:
        same(text, "", "unexpected diagnostic " + name)


def issuer_output(source, *, failed=False):
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    need(set(FAILED) <= set(names) and len(set(names)) == len(names) == 12, "provider report set")
    lines = []
    if failed:
        proof = source.splitlines()[110]
        need(proof == "  refine Eval.add rfl (fun _ _ => rfl) Eval.lit ?_ fits" and
             proof.index("Eval.lit") == 39, "failed proof site")
        lines.append(f"""{ISSUER}:111:39: error: Application type mismatch: The argument
  Eval.lit
has type
  Eval ?m.128 (Expr.lit ?m.129 ?m.131) ?m.130 (literal ?m.129 ?m.131) ?m.130
but is expected to have type
  Eval Pair.a
    (Expr.lit {{ ty := Ty.int, cat := Cat.prvalue, atLoc := "{MISMATCH}" }} 2)
    (Method.body cls s.loc Method.Arg.none m) (Value.num 1) (Method.body cls s.loc Method.Arg.none m)
in the application
  Eval.add rfl (fun x x_1 => rfl) Eval.lit""")
    for name in names:
        axioms = AXIOMS.copy()
        if failed and name in FAILED:
            axioms.insert(1, "sorryAx")
        lines.append(f"'Accumulator.{name}' depends on axioms: [{', '.join(axioms)}]")
    return "\n".join(lines) + "\n"


def baseline(base, roots, plans, schedule):
    """Check corresponding successful stages and the preceding replay boundary."""
    selected = {job[1] for job in schedule if job[0] in ("write", "check", "native")}
    selected.update(["AccumulatorPublic", "Accumulator", "B", "replay"])
    last = 0
    for job in c.schedule(plans, False):
        name = job[1]
        if name not in selected:
            continue
        status, text = stage(base, roots, job, last)
        if name == "Accumulator":
            same(text, issuer_output(regular(base / ISSUER).read_text()), "accepted issuer")
        else:
            ordinary(job, text)
        last = status["endMs"]
        selected.remove(name)
    need(not selected, "missing accepted reference")
    return last


def controls(out, text):
    names = ["positions", "incompatible", "prefixes", "observedAB", "observedBA",
             "refute", "rejectAB", "rejectBA"]
    source = regular(out / SITES).read_text()
    imports = re.findall(r"^import (\S+)$", source, re.M)
    same(imports, NATIVE + ["Theseus.Framework.Occurrence", "Theseus.Framework.SelectionMode",
                           "Theseus.Header", "Theseus.Library.Execution", "Theseus.Logic.WP"], "control imports")
    same(re.findall(r"^theorem (\S+)", source, re.M), names, "controls")
    for order in ("AB", "BA"):
        need(f"theorem observed{order} : OutcomeOf Pair.client{order} (.normal 8)" in source and
             f"theorem reject{order} : ¬ VerifiedMain Pair.client{order} (· = 7) (fun _ => False)" in source,
             "different observation or rejection")
    reports = ["BadSites." + n for n in names]
    same(c.audit_text("BadSites", source, text, set()),
         dict(axioms=[[n, AXIOMS] for n in reports], duplicateOccurrences=[], endpoints=[], commands=[]),
         "control reports")
    same(text, "".join(f"'{n}' depends on axioms: [{', '.join(AXIOMS)}]\n" for n in reports),
         "control output")
    return reports


def review(edit, out, prefix):
    base = edit / "work"
    plans = reference(edit)
    units, schedule = selection(plans), list(jobs(plans))
    roots = c.search_roots(prefix)
    for m in NATIVE + ["Accumulator", "AccumulatorPublic", "BadSites"]:
        need(not any(os.path.lexists(d / (m + ".olean")) for d in roots), "shadowed module " + m)
    doc = sources(base, out, units, schedule)
    delta = {t["mod"]: native_delta(base, out, t) for t in units}
    last = baseline(base, roots, plans, schedule)
    invocations, reports = {}, []
    for job in schedule:
        role, name = job[:2]
        failed = name == "Accumulator"
        status, text = stage(out, roots, job, last, failed=failed)
        if failed:
            same(text, issuer_output(regular(out / ISSUER).read_text(), failed=True),
                 "expected only the literal mismatch and dependent diagnostics")
        elif name == "BadSites":
            reports = controls(out, text)
        else:
            ordinary(job, text)
        last = status["endMs"]
        invocations[name] = dict(role=role, status=status,
                                 logs={f: digest(out / "logs" / name / f) for f in LOGS})
    return dict(schema="theseus.bad-supply/1", input=doc, publicContract=digest(out / CONTRACT),
                priorHeader=digest(base / r.EDIT), nativeDelta=delta, stagedSites=digest(out / SITES),
                mismatch=dict(site=MISMATCH, actual=2, expected=1, failed=ISSUER + ":111:39",
                              recoveryOnly=["Accumulator." + n for n in FAILED]),
                reports=reports, invocations=invocations, order=list(invocations), newBodyCredits=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("relink", type=canonical)
    parser.add_argument("rejected", type=canonical)
    parser.add_argument("--prefix", type=canonical, default=c.default_prefix())
    args = parser.parse_args()
    print(json.dumps(review(args.relink, args.rejected, args.prefix), sort_keys=True, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        sys.exit(f"bad supply audit failed: {exc}")
