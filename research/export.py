"""Export the pinned standalone Lake package, with its original tests and study records."""
import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REV = "fe4cee39cd5c8c4568048d37e15b8c733781ac5e"
TREE = "a29cd4a76deeb223b6475485e18df1d9b4243098"


def export(dst):
    # Only local history is consulted. Refuse shallow or unrelated checkouts.
    tree = subprocess.check_output(["git", "rev-parse", "--verify", REV + "^{tree}"],
                                   text=True, cwd=ROOT).strip()
    if tree != TREE:
        raise SystemExit("Missing pinned source. Use a full clone of Theseus.")
    dst.mkdir(parents=True)
    with subprocess.Popen(["git", "archive", "--format=tar", REV], cwd=ROOT,
                          stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "-xf", "-"], cwd=dst, stdin=archive.stdout, check=True)
        if archive.wait():
            raise SystemExit("Failed to export the pinned tree")
    subprocess.run(["sha256sum", "-c", "--quiet", "docs/LogicVersion.sha256"], cwd=dst, check=True)
    print(f"Exported {REV} to {dst}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory outside the product tree")
    export(parser.parse_args().destination.resolve())
