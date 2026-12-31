"""Replay a double-rounding impossibility from two adjacent binary64 inputs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
cli = (here.parents[1] / ".lake/build/bin/theseus").resolve()
clang = shutil.which(os.getenv("CXX", "clang++-22")) or shutil.which("clang++")

# In [1, 2), a BF16 step is 2^45 binary64 steps. Generate the first
# midpoint and its successor. Derive nearest-even labels in integer units.
step = 1 << (52 - 7)
inputs = [(1023 << 52) + step // 2 + i for i in (0, 1)]


def expected(raw):
    q, r = divmod(raw - (1023 << 52), step)
    up = 2 * r > step or (2 * r == step and q % 2 == 1)
    return (127 << 7) + q + int(up)


def check(work):
    def run(*args):
        result = subprocess.run([cli, *args, "--json"], cwd=work, text=True,
                                stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout)
        return json.loads(result.stdout)

    src = work / "convert.cpp"
    shutil.copyfile(here / src.name, src)
    (work / "compile_commands.json").write_text(json.dumps([dict(
        file=str(src), directory=str(work), arguments=[clang, "-std=c++20", "-c", str(src)])]))
    rows = [dict(args=[x], expected=expected(x)) for x in inputs]
    (work / "cases.json").write_text(json.dumps(dict(cases=rows), indent=2))

    # Independently check the old and patched conversions on the host.
    subprocess.run([clang, "-std=c++20", "-O2", "-fno-fast-math",
                    here / "native.cpp", "-o", work / "native"], check=True)
    lines = subprocess.check_output([work / "native"], text=True,
                                    input="".join(f"{x}\n" for x in inputs)).splitlines()
    native = [list(map(int, line.split())) for line in lines]
    print("binary64 input      old f32    bf16    fixed f32  bf16    required")
    for x, (f, old, odd, new) in zip(inputs, native):
        print(f"0x{x:016x}  0x{f:08x} 0x{old:04x}  0x{odd:08x} 0x{new:04x}  0x{expected(x):04x}")
    if (len(native) != 2 or native[0][:2] != native[1][:2] or
            [row[3] for row in native] != [expected(x) for x in inputs]):
        raise SystemExit("Unexpected native rounding results")

    run("init")
    run("inspect", "--target", "cast", "--function", "convert(unsigned long)")
    run("generate", "--target", "cast")
    for cmd, status in [("repairability", "impossible"), ("requirements", "minimum_information")]:
        result = run(cmd, "--target", "cast", "--editable", "bf16", "--request",
                     "cases.json", "--out", cmd)
        trust = result.get("trust", {}).get("replay")
        print(cmd, result["status"], trust, flush=True)
        if result["status"] != status or trust != "empty-kernel":
            raise SystemExit("Unexpected proof result")
        if cmd == "repairability":
            a, b = result["conflict"]
            if (not result["inhabited"] or a["key"] != b["key"] or
                    a["key"][1] != [native[0][0]] or a["expected"] == b["expected"]):
                raise SystemExit("Unexpected conflict")
            print(f"both calls observed 0x{a['key'][1][0]:08x}", flush=True)
        elif result["bits"] != 1:
            raise SystemExit("Unexpected message width")
        else:
            print("minimum extra bits", result["bits"])


if __name__ == "__main__":
    if not cli.is_file() or not clang:
        raise SystemExit("Build Theseus first and put Clang 22 on PATH.")
    if len(sys.argv) == 2:
        out = Path(sys.argv[1]).resolve()
        out.mkdir()
        check(out)
    elif len(sys.argv) == 1:
        with tempfile.TemporaryDirectory() as out:
            check(Path(out).resolve())
    else:
        raise SystemExit("Usage: python3 check.py [new-output-directory]")
