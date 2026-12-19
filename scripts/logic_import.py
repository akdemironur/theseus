"""Compatibility entry point for older scripts. Use 'theseus import' directly."""
from argparse import ArgumentParser
import os

if __name__ == "__main__":
    # Accept the original argparse option order and --name= syntax.
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source")
    parser.add_argument("output")
    parser.add_argument("--name", required=True)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    binary = ".lake/build/bin/theseus"
    cmd = [binary] if os.access(binary, os.X_OK) else ["lake", "exe", "theseus"]
    cmd.extend(["import", args.source, args.output, "--name", args.name])
    if args.write:
        cmd.append("--write")
    os.execvp(cmd[0], cmd)
