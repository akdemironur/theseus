"""Build and check the C++ clause index from the current Lean environment."""
import argparse
import ast
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/clauses.json"
TABLE = ROOT / "docs/ClauseCoverage.md"
SUITES = ["logic_import", "integral_conversions", "integral_shift", "argument_events"]


def validate(data):
    version = (data["schema"], data["language"], data["draft"], data["target"], data["abi"])
    if version != (1, "C++20", "N4861", "x86_64-pc-linux-gnu", "LP64"):
        raise ValueError(f"Unreviewed coverage target {version}")
    seen = set()
    for row in data["rows"]:
        if not row["paragraphs"] or not row["theorems"] or not row["scope"].strip():
            raise ValueError(f"Incomplete clause entry {row}")
        if row["positive"] == row["negative"]:
            raise ValueError("The two test controls must differ")
        for ref in row["paragraphs"]:
            if not re.fullmatch(r"[a-z]+(?:\.[a-z]+)+/[1-9]\d*(?:\.\d+)*", ref) or ref in seen:
                raise ValueError(f"Invalid or duplicate paragraph {ref}")
            seen.add(ref)
        for name in row["theorems"]:
            if not re.fullmatch(r"Theseus(?:\.[A-Za-z_]\w*)+", name):
                raise ValueError(f"Invalid Lean name {name}")
    if not seen:
        raise ValueError("Empty clause index")


def resolve(names):
    # Use Lean's declaration kind, module and source range, including for
    # declarations whose namespace differs from their filename.
    query = """
import Lean
import Theseus.Frontend.Integral
import Theseus.Framework.IntegralShift
import Theseus.ArgumentEvents
open Lean
run_cmd do
  let env ← getEnv
  for n in [NAMES] do
    let some (.thmInfo _) := env.find? n | throwError "Missing theorem {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    let some loc ← findDeclarationRanges? n | throwError "Missing source for {n}"
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    IO.println s!"{n} {env.header.moduleNames[idx.toNat]!} {loc.selectionRange.pos.line}"
"""
    query = query.replace("NAMES", ", ".join("`" + n for n in sorted(names)))
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                          input=query, text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    links = {}
    for line in proc.stdout.splitlines():
        name, module, number = line.split()
        file = module.replace(".", "/") + ".lean"
        short = name.rsplit(".", 1)[1]
        if short not in (ROOT / file).read_text().splitlines()[int(number) - 1]:
            raise ValueError(f"Stale build for {name}. Run lake build.")
        label = ".".join(name.split(".")[-2:])
        links[name] = f"[`{label}`](../{file}#L{number})"
    if links.keys() != names:
        raise ValueError("Incomplete Lean declaration inventory")
    return links


def control(ref):
    path, name = ref.split("#")
    file = (ROOT / path).resolve()
    if not file.is_relative_to(ROOT / "tests") or not name.isidentifier():
        raise ValueError(f"Invalid test reference {ref}")
    source = file.read_text()
    if file.suffix == ".py":
        lines = [d.lineno for d in ast.parse(source).body
                 if isinstance(d, ast.FunctionDef) and d.name == name]
    elif file.suffix == ".lean":
        lines = [i for i, s in enumerate(source.splitlines(), 1)
                 if re.match(rf"^theorem {name}\b", s)]
    else:
        raise ValueError(f"Unknown test format {path}")
    if len(lines) != 1:
        raise ValueError(f"Expected one test declaration for {ref}")
    return f"[`{name}`](../{path}#L{lines[0]})"


def render(data):
    validate(data)
    rows = data["rows"]
    links = resolve({n for row in rows for n in row["theorems"]})
    draft = data["draft"]
    output = [
        "# C++ clauses checked in Theseus", "",
        f'{data["language"]} draft **{draft}** · `{data["target"]}` · {data["abi"]}', "",
        "Each row gives a limited claim about the Lean model or its type rules. "
        "Clang elaboration and the JSON translation remain trusted. "
        "See the [frontend](Frontend.md), [call assumptions](Evaluation.md) "
        "and [full feature guide](../COVERAGE.md).", "",
        "| Paragraph | Lean theorems | Positive test | Negative test | Scope |",
        "| --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        refs = [f"[`{p}`](https://timsong-cpp.github.io/cppwp/{draft.lower()}/{p.replace('/', '#')})"
                for p in row["paragraphs"]]
        cells = [", ".join(refs), ", ".join(links[n] for n in row["theorems"]),
                 control(row["positive"]), control(row["negative"]), row["scope"]]
        if any("|" in s or "\n" in s for s in cells):
            raise ValueError(f"Malformed Markdown row {cells}")
        output.append("| " + " | ".join(cells) + " |")
    output.extend(["", "After `lake build`, run `python3 -B scripts/clauses.py --test` to check "
                   "the table and run the regressions. To update the table, edit "
                   "[clauses.json](clauses.json) and run `python3 -B scripts/clauses.py --write`.", ""])
    return "\n".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the Markdown table")
    mode.add_argument("--test", action="store_true", help="also execute the regression suites")
    args = parser.parse_args()
    table = render(json.loads(SOURCE.read_text()))
    if args.write:
        TABLE.write_text(table)
    elif not TABLE.exists() or TABLE.read_bytes() != table.encode():
        raise SystemExit("Stale docs/ClauseCoverage.md. Run python3 -B scripts/clauses.py --write.")
    if args.test:
        for suite in SUITES:
            subprocess.run([sys.executable, "-B", f"tests/{suite}.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
