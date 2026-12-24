"""Check specialization identity, both linked calls and a mismatched selection."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
INPUT = Path("examples/library")
HEADER = INPUT / "search.hpp"
SELECTOR = INPUT / "search_selection.cpp"
OPTIONS = ["--include", INPUT, "--instantiate", SELECTOR]


def check(source, answer):
    args = [CLI, "--all", "--fuel", "2000", "--nodes", "4000000", "--link", HEADER, *OPTIONS, source]
    assert subprocess.check_output(args, text=True) == f"complete\nok {answer}\n"


def mismatch(directory, elem, capacity):
    # The caller needs Cursor<unsigned, 2>. Hold one argument fixed.
    selector = directory / "selector.cpp"
    selector.write_text(f"""#include "search.hpp"
int represented() {{
    {elem} numbers[{capacity}]{{}};
    search::Range<{elem}> r{{0u, 2u, 0}};
    return int(search::cursor_index(numbers, r));
}}
""")
    target = directory / "missing.lean"
    cmd = [CLI, "import", INPUT / "search_cursor.cpp", target, "--name", "Search.missing",
           "--link", HEADER, "--include", INPUT, "--instantiate", selector, "--write"]
    result = subprocess.run(cmd, text=True, capture_output=True)
    assert result.returncode == 1, result
    assert "specialization absent or incompatible with selection" in result.stderr, result
    assert not target.exists()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, "scripts/library_imports.py", "--family", "Search",
                    *(["--write"] if args.write else [])], check=True)
    check(INPUT / "search_pointer.cpp", 1)
    check(INPUT / "search_cursor.cpp", 2)
    with tempfile.TemporaryDirectory() as path:
        mismatch(Path(path), "int", 2)
        mismatch(Path(path), "unsigned", 4)
