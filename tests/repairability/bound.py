"""Full 16×64 decision problem. No input pair or order is singled out."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


repo = Path(__file__).resolve().parents[2]
tool = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else repo / ".lake/build/bin/theseus"


def expected(a, b):
    if a == 0xE0:
        return int(b >= 0xA0)
    if a == 0xED:
        return int(b < 0xA0)
    return 1


def check(root):
    def run(*args):
        result = subprocess.run([tool, *args, "--json"], cwd=root, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                                capture_output=True, text=True, timeout=900)
        assert result.returncode == 0, (result.stdout[-2048:], result.stderr[-512:])
        return json.loads(result.stdout)

    src = root / "decoder.cpp"
    shutil.copyfile(repo / "examples/interface/decoder.cpp", src)
    cc = shutil.which("clang++-22") or shutil.which("clang++")
    (root / "compile_commands.json").write_text(json.dumps([dict(
        directory=str(root), file=str(src), arguments=[cc, "-std=c++20", "-c", str(src)])]))
    run("init")
    run("inspect", "--target", "gate", "--function", "accept(int, int)")
    run("generate")
    cases = [dict(args=[a, b], expected=expected(a, b))
             for a in range(224, 240) for b in range(128, 192)]
    (root / "labels.json").write_text(json.dumps(dict(cases=cases, bound=True)))
    r = run("repairability", "--target", "gate", "--editable", "in_range",
            "--request", "labels.json", "--nodes", "200000", "--out", "evidence")
    assert r["status"] == "impossible" and r["trust"]["replay"] == "empty-kernel"
    assert r["minimumFailures"] == 64 and len(r["disjointPairs"]) == 64
    assert len({i for pair in r["disjointPairs"] for i in pair}) == 128
    for i, j in r["disjointPairs"]:
        assert cases[i]["expected"] != cases[j]["expected"]
        assert cases[i]["args"][1] == cases[j]["args"][1]
    print(f"{len(cases)} inputs, {r['minimumFailures']} disjoint conflicts, {r['trust']['replay']}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus-bound-") as tmp:
        check(Path(tmp).resolve())
