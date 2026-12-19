"""Opt-in verification condition generation. See docs/Conditions.md."""
from argparse import ArgumentParser
from dataclasses import asdict
from pathlib import Path
import os
import re
import sys
from tempfile import mkdtemp

from proof_campaign import BOUNDARIES, ROOT, Case, checked, draws, execute
from source_views import digest, run, setup, write

sys.path.insert(0, str(ROOT / "tests"))
from framework_conditions import FIX, verify
sys.path.remove(str(ROOT / "tests"))


def variant(case):
    original = (FIX / "erase.cpp").read_text()
    loop, rest = original.split("int main()")
    slot = rest[rest.index("void clear_one"):]
    n = case.k
    values = [31] + [case.n + (i % 2 if case.shape % 2 else 0) for i in range(n)] + [43]
    final = values.copy()
    final[1:1+n] = [0] * n
    if final[0] != 31 or final[-1] != 43:
        raise ValueError("changed sentinel")
    observed = sum(i*x for i, x in enumerate(final, 1)) % 251
    checksum = " + ".join(f"{i+1} * cells[{i}]" for i in range(n+2))
    cpp = "\n" * (case.shape % 4 + 1) + "int unrelated(int z) { return z; }\n"
    cpp += loop.replace("    ", " " * (case.n % 6 + 1))
    cpp += f"""int main() {{
    int cells[{n+2}]{{{", ".join(map(str, values))}}};
    clear_all(cells + 1, {n});
    return ({checksum}) % 251;
}}

""" + slot
    cpp = re.sub(r"\b(count|data|cells|x)\b", lambda m: f"arg_{m[1]}_{case.n}", cpp)
    return cpp, dict(inputs=values, final=final, count=n, allowed=[observed])


def compare(folder, record):
    answer, = record["spec"]["allowed"]
    expected = f"ok {answer}\n"
    try:
        execute(folder, [answer], record, nodes=10_000_000)
    except ValueError:
        if (record.get("search_status") != 6 or record["diagnostics"] or
                record["search"] != "incomplete nodes\n" + expected or
                record["native"] != [answer] * 4 or record["fixed"] != expected):
            raise
        # Keep the unmerged cutoff and repeat the same input using the
        # range campaign's checked state coalescing comparison.
        complete = run(folder, record, "coalesced", os.environ["THESEUS"],
                       "--all", "--coalesce", "--fuel", "2000", "--nodes", "500000", "case.cpp")
        if complete != "complete\n" + expected:
            raise ValueError("coalesced comparison incomplete or wrong")
        record["coalesced_complete"] = True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    args = parser.parse_args()
    if "EPHYRA_TESTS" not in os.environ:
        parser.error("set EPHYRA_TESTS explicitly")
    checked("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml", "--example", "proofs")
    work = Path(mkdtemp(prefix="theseus-conditions-")).resolve()
    print(work, flush=True)
    setup(work)
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    tasks = draws("reverse")
    if args.boundaries:
        tasks += [("edge", str(i), Case("reverse", *row)) for i, row in enumerate(BOUNDARIES["reverse"])]
    if not tasks:
        parser.error("no cases selected")
    summary = dict(driver=digest(Path(__file__).read_text()),
                   settings={k: v for k, v in os.environ.items() if k.startswith("EPHYRA_")},
                   tasks=[(kind, point, asdict(c)) for kind, point, c in tasks],
                   failures={}, passed=[])
    write(work / "summary.json", summary)
    for i, (origin, point, case) in enumerate(tasks):
        folder = work / f"{i:04d}"
        folder.mkdir()
        source, spec = variant(case)
        (folder / "case.cpp").write_text(source)
        record = dict(origin=origin, point=point, case=asdict(case), spec=spec)
        try:
            compare(folder, record)
            verify(folder, record, cleanup=i == 0)
            print(i, origin, point, case, record["conditions"], flush=True)
            summary["passed"].append(i)
        except Exception as error:
            summary["failures"][str(i)] = str(error)
            print(i, origin, point, str(error)[:240], flush=True)
        finally:
            write(folder / "record.json", record)
            write(work / "summary.json", summary)
    if summary["failures"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
