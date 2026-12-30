"""Optional integration test against a local, trusted mapnik-proof checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
OPS = "src_over clear src dst dst_over src_in dst_in src_out dst_out src_atop dst_atop xor".split()


def normalized(path):
    """Ignore provenance, location strings, the selected symbol and line wrapping."""
    header, text = path.read_text().split("\n", 1)
    if not re.fullmatch(r"-- Theseus source [0-9a-f]{64}", header):
        raise ValueError(f"missing generated source header in {path}")
    symbol = text.split("def App.symbol : String := ")[-1].strip()
    if not re.fullmatch(r'"[A-Za-z0-9_]+"', symbol) or text.count(symbol) != 2:
        raise ValueError(f"expected a single leaf function in {path}")
    text = re.sub(r'atLoc := "[^"]+"', 'atLoc := ""', text.replace(symbol, '"selected"'))
    return re.findall(r'"[^"]*"|[^\s"]+', text)


def exercise(args, op, project):
    fixture = args.fixture
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    if not compiler:
        raise RuntimeError("Clang 22 required")

    def invoke(*argv):
        proc = subprocess.run([args.exe, *argv, "--json"], cwd=project,
                              text=True, capture_output=True, timeout=600)
        if proc.returncode:
            raise RuntimeError(f"{op} {argv[0]}: {proc.stdout[:2000]} {proc.stderr[:500]}")
        return json.loads(proc.stdout)

    cls = "comp_op_rgba_" + op
    source = fixture / "source/instantiate.cpp"
    method = f"agg::{cls}<agg::rgba8T<agg::linear>, agg::order_rgba>::blend_pix"
    flags = [f"-I{fixture / 'include'}", f"-I{fixture / 'deps/agg/include'}", f"-DCOMPOSITOR={cls}"]
    (project / "compile_commands.json").write_text(json.dumps([{
        "directory": str(project), "file": str(source),
        "arguments": [compiler, "-std=c++20", *flags, "-c", str(source)]
    }]))
    target = project / "verification" / op
    evidence = fixture / "evidence" / op
    report = invoke("start", "--target", op, "--function", method)
    expected = fixture / "deps/agg/include/agg_pixfmt_rgba.h"
    if Path(report["file"]) != expected or not report["signature"].startswith(method + "("):
        raise RuntimeError(f"wrong method selected for {op}")
    if normalized(target / "Imported.lean") != normalized(evidence / "Imported.lean"):
        raise RuntimeError(f"translation differs for {op}")
    print(op, "matched", report["translation"], flush=True)
    if not args.replay:
        return

    # Assemble the same statement as the fixture's verify.py. Reuse only
    # author files. The import, source receipt and lock are always fresh.
    first, *rest = op.split("_")
    name = first + "".join(s.title() for s in rest)
    math = (fixture / "MathPixel.lean").read_text()
    contract = (fixture / "Contract.lean").read_text().replace(
        "import MathPixel\n", "").replace("import Theseus.Behavior\n", "")
    (target / "Spec.lean").write_text(
        "import Imported\nimport Theseus.Behavior\n" + math + contract +
        f"\ndef App.Claim (p : Theseus.Program) := PD.Exact p App.symbol .{name}\n")
    shutil.copyfile(evidence / "Proof.lean", target / "Proof.lean")
    for helper in ["ExprEval.lean", "Drive.lean", "Signed.lean", "Words.lean"]:
        shutil.copyfile(fixture / helper, target / helper)
    lock = invoke("lock", "--target", op)
    if lock["boundary"]["profile"] != "semantic":
        raise RuntimeError(f"expected a semantic statement for {op}")
    result = invoke("trust", "--target", op, "--expect-lock", lock["lock"])
    if (result["status"] != "verified" or result["trust"]["replay"] != "empty-kernel"
            or result["lock"] != lock["lock"] or result["trust"]["statement"] != lock["boundary"]):
        raise RuntimeError(f"replay failed for {op}")
    print(op, "verified", lock["lock"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--op", choices=OPS, action="append")
    parser.add_argument("--exe", type=Path, default=ROOT / ".lake/build/bin/theseus")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--replay", action="store_true", help="compile and replay trusted Lean sources")
    args = parser.parse_args()
    args.fixture = args.fixture.resolve()
    args.exe = args.exe.resolve()

    def run(op):
        with tempfile.TemporaryDirectory() as folder:
            exercise(args, op, Path(folder).resolve())

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run, args.op or OPS))


if __name__ == "__main__":
    main()
