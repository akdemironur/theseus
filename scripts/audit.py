"""Check Lean's axiom reports and the sources of all product proofs."""
from pathlib import Path
import re
import sys

from axiom_report import check_axioms

# Include diagnostics and comments. Interpolation can contain Lean terms.
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|partial|unsafe|axiom|native_decide|implemented_by|ofReduceBool|ofReduceNat)\b"
)


def audit(output):
    count = check_axioms(Path("tests/Audit.lean").read_text(), output, "Theseus")
    if not count:
        raise ValueError("empty axiom inventory")
    modules = set(re.findall(r"^SDK source (Theseus\.[\w.]+)$", output, re.M))
    if not {"Theseus.SDK", "Theseus.Behavior"} <= modules or \
            f"SDK total {len(modules)}" not in output.splitlines():
        raise ValueError("missing proof SDK inventory")
    paths = {Path(name.replace(".", "/") + ".lean") for name in modules}
    # Also cover new proof sources before they join the import graph.
    for tree in ["Theseus/Logic", "Theseus/Library", "Theseus/Framework"]:
        paths.update(Path(tree).rglob("*.lean"))
    paths.update(p for p in Path("Theseus").glob("*.lean") if p.name != "Frontend.lean")
    paths.update(Path("tests") / f"{name}.lean"
                 for name in ["Audit", "Behavior", "LogicClients", "LogicDependencies"])
    pilots = set(Path("examples/pilots").rglob("*.lean")) | set(Path("examples/pilots").rglob("*.lean.in"))
    pilots.update(Path("examples/minivector").glob("*.lean"))
    if not pilots:
        raise ValueError("no pilot proofs")
    for path in sorted(paths | pilots):
        for line, text in enumerate(path.read_text().splitlines(), 1):
            if hit := FORBIDDEN.search(text):
                raise ValueError(f"{path}:{line}: forbidden proof token {hit[0]!r}")
    print(f"Audited {count} declarations, {len(modules)} SDK imports and {len(paths | pilots)} sources")


if __name__ == "__main__":
    report = sys.stdin.read()
    print(report, end="")
    try:
        audit(report)
    except ValueError as error:
        sys.exit(str(error))
