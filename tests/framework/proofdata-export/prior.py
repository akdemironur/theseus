"""Compile just the two unmodified version-one parent buffers in new directories."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import subprocess
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EDITOR = ROOT / "verification/deterministic/editor/check.py"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, value):
    with path.open("x") as f:
        json.dump(value, f, sort_keys=True, indent=2)
        print(file=f)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(target, label, cwd, args, path, src=None, **options):
    env = dict(PATH=os.environ["PATH"], HOME=os.environ["HOME"], LC_ALL="C.UTF-8",
               LEAN_NUM_THREADS="1", LEAN_PATH=path, TMPDIR=str(target / "tmp"), **options)
    write(target / (label + ".command.json"), dict(cwd=str(cwd), args=args, env=env))
    if src:
        (target / (label + ".lean")).write_bytes(src)
    start = monotonic_ns()
    result = subprocess.run(args, cwd=cwd, env=env, input=src, capture_output=True, timeout=180)
    elapsed = monotonic_ns()-start
    (target / (label+".stdout")).write_bytes(result.stdout)
    (target / (label+".stderr")).write_bytes(result.stderr)
    write(target / (label+".status.json"), dict(exit=result.returncode, elapsedNs=elapsed))
    require(result.returncode == 0 and not result.stderr, f"inspect {target}/{label}.stdout and .stderr")
    return result.stdout.decode()


def priors(live, fresh, out):
    reader = runpy.run_path(str(EDITOR), run_name="editor_snapshots")
    meta = reader["read"](live / "session.json")
    # Consume text only. Reconstruct each original buffer and check its original
    # versioned diagnostics. The new offline checker establishes acceptance.
    require(digest(EDITOR.parent/"snapshots.py") == meta["scripts"]["snapshots.py"], "changed reconstruction")
    require(digest(fresh/"envelope.json") == meta["envelope"], "different release")
    book = reader["literal"](fresh/"envelope.json")
    report = {}
    for side, suffix in reader["PROOFS"].items():
        name = "Receipt"+suffix
        current = reader["text"](reader["source"](name))
        old = reader["original"](side,current,reader["text"](reader["source"]("Reuse"+suffix)))
        require((live/"work"/reader["PLANS"][side]).read_text() == book["plans"][side], "wrong plan")
        for mod, text in (("Generated"+side,book["native"][side]["code"]),(name,old)):
            snap = reader["read"](live/(mod+"-1.json"))
            reader["validate"](snap,side,mod,1,live/"work",[text])
            require((live/"versions"/(mod+"-1.lean")).read_bytes() == text.encode(), "different prior")
            report[mod] = snap["textHash"]
    require(set(f.stem for f in (live/"deps").glob("*.olean")) == set(meta["objects"]), "extra object")
    for mod, value in meta["objects"].items():
        require(digest(live/"deps"/(mod+".olean")) == value, f"changed prior input {mod}")
    paths = meta["path"].split(os.pathsep)
    require(paths[0] == str(live/"deps"), "changed snapshot scope")
    lean = Path(meta["command"][0])
    require(book["environment"]["ids"][str(lean)] == digest(lean), "different compiler")
    require(paths[1:] == book["environment"]["search"][1:6], "changed compiler dependencies")
    out.mkdir()
    (out / "tmp").mkdir()
    write(out / "editor-checked.json", report)
    inputs = dict(live=str(live), fresh=str(fresh), compiler=str(lean), compilerId=digest(lean),
                  envelopeId=digest(fresh/"envelope.json"), objects=meta["objects"],
                  search=meta["path"], parents={})
    for side, suffix in reader["PROOFS"].items():
        module = "Receipt"+suffix
        decl = reader["PARENTS"][side]
        work = out / module
        work.mkdir()
        receipt = reader["PLANS"][side]
        src = work/(module+".lean")
        obj = work/(module+".olean")
        src.write_bytes((live/"versions"/(module+"-1.lean")).read_bytes())
        (work/receipt).write_bytes((live/"work"/receipt).read_bytes())
        require(digest(src) == report[module], "not v1")
        expected = [r["message"] for r in reader["read"](live/(module+"-1.json"))["publications"][-1]["diagnostics"]]
        output = run(out, module, work, [str(lean), "-j1", "-R", ".", "-o",obj.name,src.name], meta["path"])
        require(output.splitlines() == expected, f"different acceptance record {module}")
        inputs["parents"][module] = dict(decl=decl, version=1, sourceId=digest(src), receipt=receipt,
                                         receiptId=digest(work/receipt), objectId=digest(obj), diagnostics=expected)
        print("Checked",decl,"against original version 1",flush=True)
    write(out/"priors.json",inputs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("live","fresh","out"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    priors(args.live.resolve(strict=True),args.fresh.resolve(strict=True),args.out.resolve())
