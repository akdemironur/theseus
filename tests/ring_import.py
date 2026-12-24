"""Check or deliberately refresh the selected upstream library and both clients."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CLI = Path(shutil.which(os.environ.get("THESEUS", ".lake/build/bin/theseus"))).resolve()
CLANG = os.environ.get("CLANGXX") or next(
    name for name in ["clang++", *[f"clang++-{n}" for n in range(23, 15, -1)]]
    if shutil.which(name))
ROOT = Path("third_party/ring-span-lite")
INCLUDE = ROOT / "include"
HEADER = INCLUDE / "nonstd/ring_span.hpp"
INPUT = Path("examples/library")
SELECTOR = INPUT / "ring_selection.cpp"
OUTPUT = Path("Theseus/Library/Ring")
OPTIONS = ["--include", INCLUDE, "--instantiate", SELECTOR]
FLAGS = ["-x", "c++", "--target=x86_64-pc-linux-gnu", "-std=c++20", "-pedantic-errors",
         "-ffp-contract=off", "-fno-color-diagnostics", f"-I{INCLUDE}"]
FILES = {"Library": (HEADER, None), "Window": (INPUT / "window.cpp", 20),
         "Weighted": (INPUT / "weighted.cpp", 50)}


def configuration():
    for f, expected in [
        (HEADER, "9cdd8ffbfdaf35efe0050f53667370bee49082dc445118a76198d492a68ac9a3"),
        (ROOT / "LICENSE.txt", "c9bff75738922193e67fa726fa225535870d2aa1059f91452c411736284ad566")
    ]:
        if sha256(f.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Unexpected ring-span-lite v0.7.0 digest for {f}")
    test = """#include <nonstd/ring_span.hpp>
#if __has_include(<nonstd/ring_span.tweak.hpp>) || defined(NDEBUG)
#error unexpected tweak file or disabled assertions
#endif
#if nsrs_USES_STD_RING_SPAN || nsrs_CONFIG_POPPER_EMPTY_BASE_CLASS || !nsrs_HAVE_NO_UNIQUE_ADDRESS
#error unexpected implementation
#endif
static_assert(__cplusplus == 202002L && sizeof(void*) == 8 && sizeof(int) == 4);
static_assert(std::is_same_v<nonstd::ring_span<int>,
    nonstd::ring_span<int, nonstd::default_popper<int>, false>>);
"""
    subprocess.run([CLANG, *FLAGS, "-fsyntax-only", "-"], input=test, text=True, check=True)
    dump = subprocess.check_output([CLANG, *FLAGS, "-fsyntax-only", "-Xclang",
                                    "-fdump-record-layouts", SELECTOR], text=True)
    flat = " ".join(dump.split())
    ring = "nonstd::ring_span_lite::ring_span<int>"
    popper = "nonstd::ring_span_lite::default_popper<int>"
    iterator = f"nonstd::ring_span_lite::detail::ring_iterator<class {ring}, false>"
    for layout in [
        f"0 | struct {popper} (empty) | [sizeof=1, dsize=1, align=1,",
        f"0 | class {ring} 0 | pointer m_data 8 | size_type m_size 16 | size_type m_capacity "
        f"24 | size_type m_front_idx 0 | struct {popper} m_popper (empty) "
        "| [sizeof=32, dsize=32, align=8,",
        f"0 | class {iterator} 0 | size_type m_idx 8 | ring_type * m_rs "
        "| [sizeof=16, dsize=16, align=8,",
    ]:
        assert layout in flat, layout


def command(name):
    source, expected = FILES[name]
    mode = ["--library"] if expected is None else ["--link", HEADER]
    return [CLI, "import", source, OUTPUT / f"{name}.lean", "--name",
            f"Theseus.Library.Ring.{name.lower()}", *mode, *OPTIONS]


def check(name):
    source, expected = FILES[name]
    if expected is not None:
        result = subprocess.check_output([CLI, "--link", HEADER, *OPTIONS, source], text=True)
        assert result == f"ok {expected}\n", result
        explored = subprocess.check_output(
            [CLI, "--all", "--coalesce", "--link", HEADER, *OPTIONS, source], text=True)
        assert explored == f"complete\nok {expected}\n", explored


def controls(directory):
    # Exercise the standalone importer independently of the shared snapshots.
    env = dict(os.environ, ELAN_TOOLCHAIN=Path("lean-toolchain").read_text().strip(),
               LEAN_PATH=subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                                 text=True).strip())
    for f in [HEADER, SELECTOR, FILES["Weighted"][0]]:
        (directory / f).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(f, directory / f)

    for name in ("Library", "Weighted"):
        subprocess.run([*command(name), "--write"], cwd=directory, env=env, check=True)

    def reject(name, reason):
        args = command(name)
        dst = directory / args[3]
        before = dst.read_bytes()
        result = subprocess.run(args, cwd=directory, env=env, text=True, capture_output=True)
        assert result.returncode == 1 and reason in result.stderr, result
        assert before == dst.read_bytes()

    subprocess.run(command("Library"), cwd=directory, env=env, check=True)
    local = directory / HEADER
    local.write_bytes(HEADER.read_bytes() + b"\n// freshness control\n")
    reject("Library", "Missing or stale translation")
    shutil.copyfile(HEADER, local)
    source = directory / FILES["Weighted"][0]
    text = source.read_text()
    source.write_text("#define NDEBUG\n" + text)
    reject("Weighted", "Incompatible preprocessed header or selector configuration")
    source.write_text(text.replace("ring_span<int>", "ring_span<int, nonstd::default_popper<int>, true>"))
    reject("Weighted", "specialization absent or incompatible with selection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate then check each module")
    args = parser.parse_args()
    configuration()
    subprocess.run([sys.executable, "scripts/library_imports.py", "--family", "Ring",
                    *(["--write"] if args.write else [])], check=True)
    for name in FILES:
        check(name)
    with tempfile.TemporaryDirectory() as tmp:
        controls(Path(tmp))
    print("Pinned ring imports, layout, fixed and complete executions and three controls passed")
