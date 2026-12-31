"""Prove two signed products and catch an accidental addition."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from infer_fold import HI, LO, predictions


SOURCE = """int product_for(const int *p, int n, int seed) {
    int product = seed;
    for (int i = 0; i < n; i++) {
        product *= p[i];
    }
    return product;
}

int product_while(const int *p, int n, int seed) {
    int i = 0;
    int product = seed;
    while (i < n) {
        product = product * p[i];
        ++i;
    }
    return product;
}
"""


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:2500]
        return result

    # In the first two rows, multiplication overflows before reaching zero.
    inputs = [([-1, 0], LO), ([2, 0], HI), ([-2], 3), ([0, -1], LO), ([0, 2], HI),
              ([], -7), ([2], -(2**30)), ([2], 2**30), ([-2, -3, 4], 5)]
    rows = [dict(xs=xs, key=k, expected=predictions(xs, k)["seeded-product"]) for xs, k in inputs]
    cases = root / "cases.json"
    intent = ["--contract", "seeded-product", "--examples", cases.name]
    for i, wrong in [(0, 0), (1, 0), (3, None), (4, None)]:
        cases.write_text(json.dumps([{**rows[i], "expected": wrong}]))
        assert cli("spec", *intent, expect="inconsistent", code=1)["index"] == 0
    cases.write_text(json.dumps(rows))
    choice = cli("spec", *intent, expect="suggestions")
    assert choice["decision"] == "explicit" and choice["candidates"] == ["seeded-product"]
    inferred = cli("spec", "--infer-fold", "--examples", cases.name, expect="suggestions")
    assert inferred["decision"] == "unique" and inferred["arguments"] == intent

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "products.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    for fn in ["product_while", "product_for"]:
        start = cli("start", "--target", fn, "--function", fn, *inferred["arguments"], expect="generated")
        contract = start["contract"]
        assert contract["name"] == "seeded-product" and contract["slots"] == 5
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
    cases.unlink()
    cli("check", "--target", "product_while", expect="checked")

    preview = cli("start", "--target", "total", "--function", "product_for",
                  "--contract", "seeded-sum", "--preview", expect="preview")
    total = root / "total.lean"
    total.write_text(preview["spec"])
    diff = cli("diff-query", "--before", total, "--after", "verification/product_for/Spec.lean",
               expect="query_changed", code=1)
    assert diff["domain"] == "incomparable" and diff["returnComparison"] == "different"
    assert diff["after"]["examples"] == rows
    for field in ["domainWitness", "reverseDomainWitness", "returnWitness"]:
        w = diff[field]
        assert all(LO <= x <= HI for x in [w["key"], *w["xs"]])
        outputs = predictions(w["xs"], w["key"])
        assert outputs["seeded-sum"] == w["before"] != w["after"] == outputs["seeded-product"]
        assert (w["before"] is None) == (field == "reverseDomainWitness")
        assert (w["after"] is None) == (field == "domainWitness")

    target = ["--target", "product_for"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    source.write_text(SOURCE.replace("product *= p[i];", "product += p[i];"))
    found = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert found["excluded"] == 2 and found["origin"]["sample"] == 2
    assert found["witness"] == dict(xs=[-2], key=3, expected=-6, observed=1)
    assert found["reviewedLock"] == digest != found["lock"]
    assert found["trust"]["replay"] == "empty-kernel"
    assert found["trust"]["translation"] == found["translation"] != trusted["trust"]["translation"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
