"""Fail the verification command on a new axiom, skipped check or placeholder proof."""

from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = set(re.findall(r"^#print axioms (\S+)", Path("tests/Audit.lean").read_text(), re.M))
found = set()
for line in sys.stdin:
    print(line, end="")
    match = re.fullmatch(r"'Theseus\.(\S+)' depends on axioms: \[(.*)\]", line.strip())
    if match:
        found.add(match[1])
        unexpected = set(match[2].split(", ")) - allowed
        if unexpected:
            sys.exit(f"unexpected axiom in {match[1]}: {unexpected}")
    no_axioms = re.fullmatch(r"'Theseus\.(\S+)' does not depend on any axioms", line.strip())
    if no_axioms:
        found.add(no_axioms[1])

if not expected or found != expected:
    sys.exit(f"missing or unexpected audit entries: {found ^ expected}")
for source in Path("Theseus").glob("*.lean"):
    if source.name == "Frontend.lean":
        continue
    if re.search(r"\b(?:sorry|admit|partial|unsafe|axiom)\b", source.read_text()):
        sys.exit(f"check forbidden declaration or proof placeholder in {source}")
