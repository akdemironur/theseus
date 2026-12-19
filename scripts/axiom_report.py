"""Check the complete Lean axiom inventory, including wrapped reports."""
import re

ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})


def check_axioms(source, output, namespace):
    """Require one matching declaration name for every #print axioms target."""
    expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
    found = set()
    lines = iter(output.splitlines())
    for line in lines:
        match = re.fullmatch(r"'(\S+)' (depends on axioms: .*|does not depend on any axioms)", line.strip())
        if not match:
            continue
        name, report = match.groups()
        if not name.startswith(namespace + "."):
            raise ValueError(f"unexpected audited declaration {name}")
        found.add(name[len(namespace) + 1:])
        if report.startswith("depends"):
            while not report.endswith("]"):
                part = next(lines, None)
                if part is None or not part.startswith(" "):
                    raise ValueError(f"incomplete axiom list for {name}")
                report += " " + part.strip()
            packed = re.fullmatch(r"depends on axioms: \[([^\[\]]+)\]", report)
            if not packed:
                raise ValueError(f"malformed axiom list for {name}")
            unexpected = {word.strip() for word in packed[1].split(",")} - ALLOWED
            if unexpected:
                raise ValueError(f"unexpected axiom in {name}: {unexpected}")
    if found != expected:
        raise ValueError(f"missing or unexpected audit entries: {found ^ expected}")
    return len(found)
