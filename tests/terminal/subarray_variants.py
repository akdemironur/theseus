"""Check Kadane loop forms against explicit contracts without training examples."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


POST_UPDATE = """int keep_before_reset(const int *p, int n) {
    int current = 0;
    int best = 0;
    for (int i = 0; i < n; ++i) {
        current += p[i];
        if (current > best) best = current;
        if (current < 0) current = 0;
    }
    return best;
}

int reset_before_keep(int n, const int *p) {
    int i = 0;
    int best = 0;
    int current = 0;
    while (i < n) {
        current += p[i];
        if (current > 0) current = 0;
        if (current < best) best = current;
        ++i;
    }
    return best;
}
"""

RESTART_MAX = """int restart_max(int n, const int *p) {
    int current = p[0];
    int best = p[0];
    for (int i = 1; i < n; ++i) {
        if (current < 0) current = p[i];
        else current += p[i];
        if (best <= current) best = current;
    }
    return best;
}
"""

RESTART_MIN = """int restart_min(const int *p, int n) {
    int i = 1;
    int best = p[0];
    int current = p[0];
    while (i < n) {
        if (current <= 0) current += p[i];
        else current = p[i];
        if (current <= best) best = current;
        ++i;
    }
    return best;
}
"""

RESTART_ZERO = """int restart_zero(const int *p, int n) {
    int current = 0;
    int best = 0;
    for (int i = 0; i < n; ++i) {
        if (0 >= current) current = p[i];
        else current = current + p[i];
        if (best < current) best = current;
    }
    return best;
}
"""

# Restarting at one loses a profitable prefix on [1, 2]. Replacing a
# fresh element by zero loses the only positive element on [-1, 2].
BAD_THRESHOLD = RESTART_ZERO.replace("restart_zero", "bad_threshold").replace("0 >=", "1 >=")
BAD_ASSIGNMENT = RESTART_MAX.replace("restart_max", "bad_assignment").replace(
    "if (current < 0) current = p[i];", "if (current < 0) current = 0;")


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "variants.cpp"
    source.write_text("\n".join([POST_UPDATE, RESTART_MAX, RESTART_MIN, RESTART_ZERO,
                                 BAD_THRESHOLD, BAD_ASSIGNMENT]))
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    for fn, name in [("keep_before_reset", "subarray-max"),
                     ("reset_before_keep", "subarray-min"),
                     ("restart_max", "subarray-max-nonempty"),
                     ("restart_min", "subarray-min-nonempty"),
                     ("restart_zero", "subarray-max"),
                     ("bad_threshold", "subarray-max"),
                     ("bad_assignment", "subarray-max-nonempty")]:
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, "--contract", name, expect="generated")
        contract = start["contract"]
        assert contract["name"] == name and contract["examples"] == 0
        length_first = fn in ["reset_before_keep", "restart_max", "bad_assignment"]
        assert contract["roles"] == (["length", "data"] if length_first else ["data", "length"])
        if fn.startswith("bad_"):
            failed = cli("check", *target, expect="lean_error", code=1)
            assert failed["module"] == "Proof" and failed["diagnostics"]
            reasons = [d["data"] for d in failed["diagnostics"]]
            assert any("subarray optimum disagrees" in r or "suffix restart disagrees" in r
                       for r in reasons), reasons
        else:
            cli("check", *target, expect="checked")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
