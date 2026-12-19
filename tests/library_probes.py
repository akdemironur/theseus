"""Check the pinned library inputs. Pass --native for the five defined C++ clients."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


EXAMPLES = Path("examples/library")
UPSTREAM = Path("third_party/ring-span-lite")
HEADER = Path("include/nonstd/ring_span.hpp")
CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
EXPECTED = {"reverse": 42, "queue_a": 0, "queue_b": 20, "window": 20, "weighted": 50}
PROFILE = """\
#include <nonstd/ring_span.hpp>
#if !defined(__linux__) || !defined(__x86_64__) || __cplusplus != 202002L
#error wrong target or language
#endif
#if __has_include(<nonstd/ring_span.tweak.hpp>)
#error unexpected tweak header
#endif
#ifdef NDEBUG
#error assertions disabled
#endif
#if nsrs_CONFIG_SELECT_RING_SPAN != nsrs_RING_SPAN_NONSTD || \\
    nsrs_CONFIG_STRICT_P0059 || nsrs_CONFIG_POPPER_EMPTY_BASE_CLASS || \\
    !nsrs_HAVE_NO_UNIQUE_ADDRESS
#error unexpected ring configuration
#endif
using Samples = nonstd::ring_span<int>;
static_assert(std::is_same_v<Samples,
    nonstd::ring_span<int, nonstd::default_popper<int>, false>>);
static_assert(sizeof(int) == 4 && sizeof(long) == 8 && sizeof(void*) == 8);
static_assert(sizeof(Samples) == 32 && alignof(Samples) == 8);
static_assert(sizeof(Samples::iterator) == 16 && alignof(Samples::iterator) == 8);
"""


def check_inputs(tmp):
    check = ["sha256sum", "--check", "SHA256SUMS"]
    subprocess.run(check, cwd=UPSTREAM, check=True)
    copy = tmp / "stale"
    shutil.copytree(UPSTREAM, copy)
    with (copy / HEADER).open("ab") as file:
        file.write(b"// edited\n")
    result = subprocess.run(check, cwd=copy, capture_output=True, text=True,
                            env=dict(os.environ, LC_ALL="C"))
    if result.returncode != 1 or f"{HEADER}: FAILED" not in result.stdout:
        raise AssertionError(result)

    source = EXAMPLES / "reverse.cpp"
    command = [CLI, "import", source, tmp / "Reverse.lean", "--name", "Probe.reverse"]
    subprocess.run([*command, "--write"], check=True)
    subprocess.run(command, check=True)
    output = subprocess.check_output([CLI, source], text=True).splitlines()
    if output != [f"ok {EXPECTED['reverse']}"]:
        raise AssertionError(output)


def check_native(tmp):
    clang = os.environ.get("CLANGXX") or shutil.which("clang++-22") or "clang++"
    for driver in (os.environ.get("GXX", "g++"), clang):
        print(subprocess.check_output([driver, "--version"], text=True).splitlines()[0])
        base = [driver, "-std=c++20", "-I", UPSTREAM / "include"]
        profile = [*base, "-x", "c++", "-fsyntax-only", "-"]
        subprocess.run(profile, input=PROFILE, text=True, check=True)
        for name, expected in EXPECTED.items():
            source = EXAMPLES / f"{name}.cpp"
            for opt in ("-O0", "-O2"):
                exe = tmp / name
                subprocess.run([*base, opt, source, "-o", exe], check=True)
                result = subprocess.run([exe], timeout=10)
                if result.returncode != expected:
                    raise AssertionError((driver, opt, name, result, expected))
                print(f"{opt} {source} returned {expected}")

        # Change only the isolated preflight, preserving both the header and clients.
        result = subprocess.run([*profile, "-DNDEBUG"], input=PROFILE,
                                text=True, capture_output=True)
        if result.returncode <= 0 or "assertions disabled" not in result.stderr:
            raise AssertionError(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check_inputs(Path(tmp))
        if args.native:
            check_native(Path(tmp))
