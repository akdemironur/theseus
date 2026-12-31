"""Prove and refute the same reviewed sensor rule in a new CMake project."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
SDK = HERE.parents[2]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def run(folder, *args):
    result = subprocess.run(args, cwd=folder, text=True, capture_output=True, timeout=600)
    if result.returncode:
        raise SystemExit(f"{args[0]} failed in {folder}\n{result.stdout}\n{result.stderr}")


def query(folder, *args, expect, code=0):
    command = [SDK / "bin/theseus", *args]
    if "--json" not in command:
        command.append("--json")
    result = subprocess.run(command, cwd=folder, text=True, capture_output=True, timeout=600)
    try:
        data = json.loads(result.stdout)
    except ValueError:
        raise SystemExit(f"Missing JSON from {args[0]}\n{result.stdout}\n{result.stderr}")
    require((result.returncode, data.get("status")) == (code, expect),
            f"Expected {expect} from {args[0]}\n{result.stdout}\n{result.stderr}")
    return data


def build(folder, source, compiler):
    folder.mkdir()
    shutil.copyfile(HERE / "CMakeLists.txt", folder / "CMakeLists.txt")
    (folder / "readings.cpp").write_text(source)
    run(folder, "cmake", "-S", ".", "-B", "build", "-G", "Ninja",
        f"-DCMAKE_CXX_COMPILER={compiler}")
    run(folder, "cmake", "--build", "build")


def review(root, reference):
    shutil.copyfile(HERE / "cases.json", reference / "cases.json")
    rule = query(reference, "spec", "--infer-count", "[0]", "--examples", "cases.json",
                 expect="suggestions")
    save(root / "inference.json", rule)
    require(rule["decision"] == "unique" and rule["countWhere"] == '[[">=",0],["<=","key"]]',
            "The examples no longer isolate the intended range. See inference.json.")
    print(f'{rule["examples"]} cases narrowed {rule["considered"]} filters to 0 <= x <= limit.',
          flush=True)
    target = ["--target", "sensor"]
    start = ["start", *target, "--function", "accepted", *rule["arguments"]]
    preview = query(reference, *start, "--preview", expect="preview")
    spec = (HERE / "Reviewed.lean").read_bytes()
    require(preview["spec"].encode() == spec, "Preview differs from Reviewed.lean. Stopping before lock.")
    query(reference, *start, expect="generated")
    require((reference / "verification/sensor/Spec.lean").read_bytes() == spec,
            "Generated contract differs from Reviewed.lean. Stopping before lock.")
    digest = query(reference, "lock", *target, expect="locked")["lock"]
    (root / "reviewed.lock").write_text(digest + "\n")
    query(reference, "pack-query", *target, "--expect-lock", digest,
          "--out", root / "readings.query.json", expect="packed")
    print("Matched Reviewed.lean and packed the statement for a second project.", flush=True)
    return digest


def check(root, app, row, digest, status):
    out = root / status
    require(row["argv"][:2] == ["theseus", "check-query"], "Unexpected candidate command.")
    result = query(app, *row["argv"][1:], "--out", out, expect=status,
                   code=0 if status == "verified" else 1)
    save(root / f"{status}.json", result)
    trust = result["trust"]
    lock = json.loads((out / "contract.lock.json").read_text())
    require(result["signature"] == row["signature"] and result["reviewedLock"] == digest
            and result["boundary"]["profile"] == "semantic" and trust["replay"] == "empty-kernel"
            and lock["boundary"] == trust["statement"]
            and lock["translation"] == result["translation"] == trust["translation"]
            == sha256((out / "Imported.lean").read_bytes()).hexdigest(),
            f"Unexpected evidence in {out}")
    print(f'{status.upper()}  {row["signature"]}  (empty-kernel replay)', flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new directory for both projects and evidence")
    args = parser.parse_args()
    require((SDK / "bin/theseus").is_file(), "Run the copy of demo.py in the installed SDK.")
    name = os.environ.get("CLANGXX") or shutil.which("clang++-22") or "clang++"
    driver = shutil.which(name)
    require(driver, "Set CLANGXX to a Clang 22 C++ compiler.")
    compiler = Path(driver).absolute()  # Preserve the clang++ driver name on symlinks.
    os.environ["PATH"] = str(compiler.parent) + os.pathsep + os.environ.get("PATH", "")
    try:
        args.directory.mkdir(parents=True)
    except OSError as error:
        parser.error(f"Choose a new output directory. {error}")
    root = args.directory.resolve()
    reference, app = root / "reference", root / "application"
    source = (HERE / "readings.cpp").read_text()
    build(reference, source, compiler)
    digest = review(root, reference)

    inclusive = source.replace("accepted(", "inclusive(")
    strict = source.replace("accepted(", "strict(").replace("<= limit", "< limit")
    build(app, inclusive + "\n" + strict, compiler)
    matches = query(app, "match-query", "--tu", "readings.cpp", "--from-query",
                    root / "readings.query.json", "--expect-lock", digest, expect="candidates")
    save(root / "candidates.json", matches)
    rows = {r["signature"].split("(")[0]: r for r in matches["candidates"] if r["match"]}
    require(matches["compatible"] == 2 and rows.keys() == {"inclusive", "strict"},
            "Expected two compatible definitions. See candidates.json.")
    print("Both layouts match. Checking behavior independently.", flush=True)
    good = check(root, app, rows["inclusive"], digest, "verified")
    require((root / "verified/Spec.lean").read_bytes() == (HERE / "Reviewed.lean").read_bytes(),
            "The proof changed the reviewed requirement.")
    bad = check(root, app, rows["strict"], digest, "refuted")
    require(len({digest, good["lock"], bad["lock"]}) == 3, "Expected three distinct locks.")
    witness = bad["witness"]
    require(witness == dict(xs=[0], key=0, expected=1, observed=0), "Unexpected counterexample.")
    print("At limit 0, [0] should count once. The strict comparison returned 0.")

    # Execute only this bundled C++ fixture. The proofs above do not run native code.
    (app / "regression.cpp").write_text(
        "int inclusive(const int*, int, int);\nint strict(const int*, int, int);\n\n"
        + bad["regression_cpp"] +
        "\nint main() {\n    return theseus_regression(inclusive) && !theseus_regression(strict)"
        " ? 0 : 1;\n}\n")
    run(app, compiler, "-std=c++20", "-DNDEBUG", "regression.cpp", "readings.cpp", "-o", "regression")
    run(app, "./regression")
    save(root / "report.json", {
        "requirement": "Count readings x with 0 <= x <= limit",
        "reviewedLock": digest,
        "checks": [{k: result[k] for k in ("signature", "status", "lock", "translation")}
                   for result in [good, bad]],
        "witness": witness, "nativeRegression": "passed",
    })
    print(f"Native regression reproduced the difference. Evidence saved in {root}")


if __name__ == "__main__":
    main()
