"""Print an ordinary, self-contained Spec.lean. No proof imports or implicit defaults."""
from pathlib import Path
import argparse
import difflib
import sys


def expand(source):
    library = (Path(__file__).resolve().parents[1] / "Theseus/Framework/ArrayView.lean").read_text()
    helpers = {block.split()[1]: block for block in library.split("\n\n") if block.startswith("def ")}
    output = []
    for line in source.splitlines(keepends=True):
        if line.startswith("-- include "):
            name = line.removeprefix("-- include ").strip()
            if name not in helpers:
                raise ValueError(f"Unknown or repeated helper {name}")
            output.append(helpers.pop(name) + "\n")
        else:
            output.append(line)
    return "".join(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--check", type=Path, help="compare with a previously materialized Spec.lean")
    args = parser.parse_args()
    spec = expand(args.source.read_text())
    if not args.check:
        sys.stdout.write(spec)
    else:
        old = args.check.read_text()
        if old != spec:
            sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), spec.splitlines(True),
                                                       str(args.check), str(args.source)))
            sys.exit(1)
