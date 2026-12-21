"""Opt-in count proofs on moved source and a generated range caller."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
from pathlib import Path
import os
import shutil
import sys

import proof_campaign as campaign
from source_views import ROOT, check_axioms, digest, run, setup, write

sys.path.insert(0, str(ROOT / "verification/deterministic/pair"))
from generate import UNITS

HEADER = UNITS["A"].sources()[0]
COUNT = UNITS["A"].sources()[2]
SUPPORT = ROOT / "tests/framework/algorithms"
PROOFS = {"CountSelection": SUPPORT / "CountSelection.lean", "CountResolve": SUPPORT / "CountResolve.lean",
          "CountLinked": ROOT / "fuzz/CountLinked.lean"}
REPORTS = {"CountSelection": ("CountSelection", 4), "CountResolve": ("CountCallSelection", 3),
           "CountLinked": ("CountLinked", 7)}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def answer(case):
    # Only the input domain comes from Search. Count every hit through the sentinel.
    spec = case.spec()
    return sum(x == spec["key"] for x in spec["inputs"][spec["first"]:spec["last"]])


def client(case):
    r = case.library()
    a = r.spec()
    ty, suffix = ("unsigned", "u") if r.unsigned else ("int", "")
    values = ", ".join(str(n) + suffix for n in a["inputs"])

    def cursor(name, idx):
        address = "xs + " + str(a[idx])
        if r.cursor:
            return f"bounded::Position<{ty}> {name}{{{address}}};"
        return f"const {ty}* {name} = {address};"

    return f"""#include "accumulation.hpp"
int main() {{
  {ty} xs[{r.capacity}]{{{values}}};
  {cursor("i", "first")}
  {cursor("j", "last")}
  return bounded::hit_count(i, j, {a["key"]}{suffix});
}}
"""


def shifted(text, case):
    require(text.count("    if (*it") == 1 and text.count("  hit_count(") == 4, "unrecognized count source")
    edited = text.replace("    if (*it", "       if (*it").replace("  hit_count(", "     hit_count(")
    return "\n" * (case.shape + 1) + edited


def translate(folder, record, case):
    for name in UNITS["A"].sources():
        dst = folder / name
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / name, dst)
    (folder / "case.cpp").write_text(client(case))
    flags = ["--include", "examples/deterministic", "--include", "examples/deterministic/a"]
    cli = os.environ["THESEUS"]
    a = [cli, *UNITS["A"].command(Path("A.lean"))[1:]]
    b = [cli, "import", "case.cpp", "ShiftClient.lean", "--name", "Pair.shifted",
         "--link", HEADER, "--declarations", *flags]
    src = folder / COUNT
    old = src.read_text()
    run(folder, record, "original", *a, "--write")
    previous = (folder / "A.lean").read_bytes()
    src.write_text(shifted(old, case))
    log = run(folder, record, "stale", *a, status=1)
    require(log.startswith("Missing or stale translation ") and (folder / "A.lean").read_bytes() == previous,
            "missing read-only rejection of stale positions")
    record["sources"] = {p: digest((folder / p).read_text()) for p in [*UNITS["A"].sources(), "case.cpp"]}
    for name, argv in [("A", a), ("ShiftClient", b)]:
        run(folder, record, "write-" + name, *argv, "--write")
        path = folder / (name + ".lean")
        saved = path.read_bytes()
        run(folder, record, "read-" + name, *argv)
        require(path.read_bytes() == saved and record["sources"][COUNT].encode() in saved,
                "changed translation or missing transitive header")
        if name == "ShiftClient":
            require(record["sources"]["case.cpp"].encode() in saved, "missing client identity")
        else:
            require(previous.split(b"def Pair.a :", 1)[1] != saved.split(b"def Pair.a :", 1)[1],
                    "source labels did not move")
    return flags


def verify(folder, record, installed):
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + installed, LEAN_NUM_THREADS="1")
    modules = ["A", "ShiftClient", *PROOFS]
    record["modules"] = {}
    for name in modules:
        path = folder / (name + ".lean")
        if name in PROOFS:
            shutil.copyfile(PROOFS[name], path)
        obj = path.with_suffix(".olean")
        output = run(folder, record, "lean-" + name, "lean", "-j1", "-DElab.async=false", "-R", ".",
                     "-o", obj.name, path.name, env=env)
        require("warning:" not in output and "error:" not in output, "diagnostics in " + name)
        reports = 0
        if name in REPORTS:
            namespace, count = REPORTS[name]
            reports = check_axioms(path.read_text(), output, "Theseus.Tests." + namespace)
            require(reports == count, "incomplete assumption reports")
        record["modules"][name] = dict(source=digest(path.read_text()), object=sha256(obj.read_bytes()).hexdigest(),
                                        reports=reports)
    output = run(folder, record, "named", "leanchecker", "-v", *modules, env=env)
    require(sorted(output.splitlines()) == sorted("replaying " + m for m in modules), "unexpected replay set")


def compare(folder, record, case, flags):
    cli = os.environ["THESEUS"]
    opts = ["--link", HEADER, *flags, "case.cpp"]
    expect = answer(case)
    fixed = run(folder, record, "fixed", cli, *opts)
    reached = run(folder, record, "choices", cli, "--all", "--coalesce", "--fuel", "10000",
                  "--nodes", "500000", *opts)
    native = run(folder, record, "native", campaign.BINARY, "native", "case.cpp",
                 *["-I" + name for name in flags[1::2]])
    require(fixed == f"ok {expect}\n" and reached == "complete\n" + fixed, "model disagreement")
    require(native.splitlines() == [str(expect)] * 4, "native disagreement")
    record["result"] = expect


def main():
    parser = ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--edge", type=int, choices=range(len(campaign.BOUNDARIES["search"])))
    source.add_argument("--case", nargs=3, type=int, metavar=("SHAPE", "CELLS", "QUERY"))
    source.add_argument("--draw", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.draw:
        require("EPHYRA_TESTS" in os.environ, "set EPHYRA_TESTS explicitly")
        cases = campaign.draws("search")
    else:
        data = args.case or campaign.BOUNDARIES["search"][args.edge]
        cases = [("case", str(args.edge), campaign.Case("search", *data))]
    require(cases, "no count cases")
    work = args.out.resolve()
    work.mkdir()
    setup(work)
    installed = os.environ.get("LEAN_PATH") or campaign.checked("lake", "env", "printenv", "LEAN_PATH").strip()
    os.environ["LEAN_PATH"] = installed
    sources = [campaign.BINARY, work / "theseus", Path(__file__).resolve(), ROOT / "fuzz/proof_search.py",
               ROOT / "fuzz/proof_campaign.py", ROOT / "verification/deterministic/pair/generate.py",
               *PROOFS.values(), *(ROOT / p for p in UNITS["A"].sources())]

    def inputs():
        return {str(p): sha256(p.read_bytes()).hexdigest() for p in sources}

    initial = inputs()
    for i, (kind, point, case) in enumerate(cases):
        folder = work / f"case-{i}"
        folder.mkdir()
        (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")
        record = dict(kind=kind, point=point, case=asdict(case), inputs=initial, path=installed, stage="start")
        try:
            flags = translate(folder, record, case)
            verify(folder, record, installed)
            compare(folder, record, case, flags)
            require(inputs() == initial, "inputs changed")
            record["stage"] = "complete"
            print(i, point, record["case"], record["result"], flush=True)
        finally:
            write(folder / "record.json", record)


if __name__ == "__main__":
    main()
