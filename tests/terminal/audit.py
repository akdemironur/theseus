"""Contract revision and audit controls. Run against an installed SDK."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(sdk):
    work = Path(tempfile.mkdtemp(prefix="theseus-audit-"))
    src = sdk / "examples/terminal/audit"
    print("External application:", work, flush=True)
    for f in ("CMakeLists.txt", "flag.cpp"):
        shutil.copy(src / f, work)
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    "-DCMAKE_CXX_COMPILER=clang++-22"], cwd=work, check=True)
    commands = []

    def invoke(*args, expected):
        r = subprocess.run([sdk / "bin/theseus", *args, "--json"], cwd=work,
                           text=True, capture_output=True, timeout=300)
        data = json.loads(r.stdout)
        commands.append((args, r.returncode, data["status"]))
        (work / "steps.json").write_text(json.dumps(commands))
        (work / f"{len(commands)}.json").write_text(r.stdout)
        print(commands[-1], flush=True)
        assert data["status"] == expected, str(data)[:1500]
        assert bool(r.returncode) == (expected in ("stale", "rejected", "lean_error", "open"))
        return data

    invoke("init", expected="initialized")
    invoke("inspect", "--target", "mut", "--function", "dutch_flag(int*, int)", expected="selected")
    invoke("generate", expected="generated")
    folder = work / "verification/mut"
    spec = folder / "Spec.lean"
    weak = (src / "Spec.lean").read_text()
    spec.write_text(weak)
    shutil.copy(src / "Proof.lean", folder)
    invoke("lock", expected="locked")
    result = invoke("audit", expected="audited")
    assert "TerminalAssessment" in result["replayed"]
    audit = result["assessment"]
    assert audit["domain"]["status"] == "witnessed"
    observations = {item["name"]: item for item in audit["observations"]}
    assert observations["App.Audit.bounded"]["unused_by_this_term"][0]["name"] == "_colors"
    assert "App.Audit.redundancy" in observations
    assert "Perm" in observations["App.Audit.loss"]["statement"]

    # A defined native observation, separate from the universal Lean proof.
    sample = "void dutch_flag(int*, int) noexcept;\nint main() {int a[2]{2,1}; dutch_flag(a,2); return a[0] != 0 || a[1] != 0;}\n"
    (work / "witness.cpp").write_text(sample)
    subprocess.run(["clang++-22", "-std=c++20", "flag.cpp", "witness.cpp", "-o", "test"],
                   cwd=work, check=True)
    subprocess.run(["./test"], cwd=work, check=True)

    # Revisions must be approved separately even if the theorem's name is unchanged.
    spec.write_text(weak.replace("fun _ _ a v => v = .unit", "fun xs _ a v => v = .unit ∧ a.Perm xs"))
    assert "Perm" in invoke("verify", expected="stale")["diff"]
    invoke("lock", "--revision", expected="locked")
    failure = invoke("audit", expected="open")
    assert "replicate" in str(failure["diagnostics"])

    witness = next(line for line in weak.splitlines() if line.startswith("theorem nonempty"))
    spec.write_text(weak.replace(witness, "theorem nonempty : True := trivial"))
    invoke("lock", "--revision", expected="locked")
    rejected = invoke("audit", expected="rejected")
    assert "explicit application" in str(rejected)
    empty = weak.replace("xs.length ≤ 2147483647 ∧ Mutable.Elements", "xs.length ≤ 2147483647 ∧ False ∧ Mutable.Elements")
    empty = empty.replace(witness, "theorem noInputs : ∀ xs key, ¬ allowed xs key := fun _ _ h => h.2.1")
    spec.write_text(empty)
    invoke("lock", "--revision", expected="locked")
    assert invoke("audit", expected="audited")["assessment"]["domain"]["status"] == "contradictory"


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve())
