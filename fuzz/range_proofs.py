"""Opt-in native proof comparison for mutable integer subranges."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import re
import sys
from tempfile import mkdtemp
from time import monotonic

from proof_campaign import ROOT, BOUNDARIES, Case, checked, draws, execute, translate
from source_views import digest, run as command, setup, write

sys.path.insert(0, str(ROOT / "tests"))
from framework_range import FIX, verify
sys.path.remove(str(ROOT / "tests"))


def prediction(c, kind):
    # The generator and shrinker preserve zero, one, and at least two cells.
    layout = c.library()
    lo, stop = 1, 1 + c.k
    inputs = [31] + [c.n + (i % 2 if c.shape % 2 else 0) for i in range(c.k)] + [43]
    states = []
    xs = inputs.copy()
    for _ in range(1 + int(layout.twice)):
        xs[lo:stop] = reversed(xs[lo:stop]) if kind == "reverse" else [1] * c.k
        if (xs[0], xs[-1]) != (31, 43) or not all(0 <= x <= 241 for x in xs):
            raise ValueError("invalid cell or sentinel")
        states.append(xs.copy())
    # Depend on all cells after each operation, without embedding expected
    # values in the caller. All intermediates fit signed int.
    checksum = sum(j * v for state in states for j, v in enumerate(state, 1))
    return dict(offset=lo, count=c.k, frame=[31, 43], inputs=inputs, states=states,
                slots=(3 + (c.k // 2 if kind == "reverse" else 0)) * len(states),
                allowed=[checksum % 251])


def source(c, kind, spec):
    src = ROOT / "examples/library/reverse.cpp" if kind == "reverse" else FIX / "paint.cpp"
    body, sep, _ = src.read_text().partition("int main()")
    if not sep:
        raise ValueError("missing fixture body")
    # Shift declaration IDs with a preceding function. Vary lexical scope
    # depth, scalar update syntax, whitespace, names and exception barrier.
    body = body.replace(" noexcept", "")
    if c.shape % 2:
        body = body.replace("int n) {", "int n) noexcept {")
    if kind == "reverse" and c.shape >= 4:
        body = body.replace("++i;", "i = i + 1;")
    depth = c.shape % 3
    body = re.sub(r"(while [^\n]+\{\n)(.*?)(\n  \})",
                  lambda m: m[1] + "{" * depth + m[2] + "}" * depth + m[3],
                  body, flags=re.DOTALL)
    fn = f"apply_{c.n}_{c.shape}"
    for word in ("data", "end", "n", "tmp", "i"):
        body = re.sub(rf"\b{word}\b", f"{word}_{c.n}", body)
    body = body.replace(f"void {kind}(", f"void {fn}(")
    prefix = "int unrelated(int x) { return x; }\n" + "\n" * (c.n % 4)
    a = spec["inputs"]
    init = ", ".join(map(str, a))
    lines = [f"int a[{len(a)}] = {{{init}}};", "int sum = 0;"]
    checksum = " + ".join(f"{j+1} * a[{j}]" for j in range(len(a)))
    for _ in spec["states"]:
        lines.extend([f"{fn}(a + 1, {c.k});", f"sum = sum + {checksum};"])
    lines.append("return sum % 251;")
    cpp = prefix + body + "int main() {\n  " + "\n  ".join(lines) + "\n}\n"
    shape = (kind, depth, c.shape >= 4 and kind == "reverse", len(spec["states"]))
    return cpp, f"_Z{len(fn)}{fn}Pii", shape


def observations(folder, record):
    spec = record["spec"]
    answer, = spec["allowed"]
    try:
        execute(folder, spec["allowed"], record)
    except ValueError:
        if (record.get("search_status") != 6 or record["diagnostics"] or
                record["search"] not in ("incomplete nodes\n", f"incomplete nodes\nok {answer}\n")):
            raise
        # Keep the original cutoff. Recheck the same program with state
        # coalescing, including the native observations before the cutoff.
        if record["fixed"] != f"ok {answer}\n" or record["native"] != [answer] * 4:
            raise ValueError("fixed or native execution disagrees")
        out = command(folder, record, "coalesced", os.environ["THESEUS"], "--all",
                      "--coalesce", "--fuel", "2000", "--nodes", "500000", "case.cpp")
        if out != f"complete\nok {answer}\n":
            raise ValueError("coalesced execution disagrees or remains incomplete")
        record["coalesced_complete"] = True


def run(folder, c, point, kind, controls=False):
    folder.mkdir()
    record = dict(case=asdict(c), point=point, kind=kind, stage="prediction",
                  assisted=True, automatic=False)
    start = monotonic()
    try:
        spec = prediction(c, kind)
        cpp, key, shape = source(c, kind, spec)
        record.update(spec=spec, source_sha256=digest(cpp), shape=shape, key=key)
        (folder / "case.cpp").write_text(cpp)
        write(folder / "input.json", record)
        record["stage"] = "native translation"
        record["program_sha256"] = digest(translate(folder, False))
        record["stage"] = "execution"
        observations(folder, record)
        verify(folder, record, kind, key, controls)
        record["stage"] = "pass"
    except Exception as error:
        record["error"] = str(error)
    record["elapsed"] = monotonic() - start
    write(folder / "result.json", record)
    print(folder.name, point, record["stage"], record.get("error", "")[:500], flush=True)
    return record


def shrink(work, c, point):
    # Synthetic incomplete invariant. Retain the index VC after reduction
    # and repeat the complete positive proof at the reduced input.
    chain = [asdict(c)]
    while True:
        candidates = sorted(c.candidates(), key=lambda v: (v.k, v.n))
        if not candidates:
            break
        best = candidates[0]
        if c.shape != best.shape or min(c.k, 2) != min(best.k, 2) or best.n + best.k >= c.n + c.k:
            raise ValueError("invalid reduction")
        result = run(work / f"reduction-{len(chain)}", best, point, "paint", True)
        if result["stage"] != "pass" or "Weak" not in result["residuals"]:
            raise ValueError("lost control or positive proof during reduction")
        chain.append(asdict(best))
        c = best
    write(work / "reduction.json", chain)
    print("synthetic missing bound", chain)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--boundaries", action="store_true")
    cli.add_argument("--shrink", action="store_true")
    args = cli.parse_args()
    work = Path(mkdtemp(prefix="theseus-range-")).resolve()
    print(work, flush=True)
    setup(work)
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    samples = draws("reverse")
    if args.boundaries:
        samples += [("edge", str(i), Case("reverse", *a))
                    for i, a in enumerate(BOUNDARIES["reverse"])]
    if not samples or (args.shrink and (len(samples) != 1 or samples[0][0] != "replay")):
        cli.error("need inputs, --shrink requires a single replay")
    tasks = [(origin, point, asdict(c)) for origin, point, c in samples]
    write(work / "samples.json", tasks)
    records = [run(work / f"{i:03d}-{kind}", c, point, kind, i == 0 and kind == "paint")
               for i, (_, point, c) in enumerate(samples) for kind in ("paint", "reverse")]
    passed = sum(r["stage"] == "pass" for r in records)
    sources = {r["source_sha256"] for r in records if "source_sha256" in r}
    shapes = {r["shape"] for r in records if "shape" in r}
    retried = sum(bool(r.get("coalesced_complete")) for r in records)
    print(f"{retried} node cutoffs completed with coalescing")
    print(f"{passed}/{len(records)} assisted proofs and witnesses, "
          f"{len(sources)} sources, {len(shapes)} shapes")
    if passed != 2 * len(samples):
        raise SystemExit(1)
    if args.shrink:
        shrink(work, samples[0][2], samples[0][1])


if __name__ == "__main__":
    main()
