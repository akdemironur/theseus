"""Check one generated Mini linkage against the installed growth proof."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import os
from pathlib import Path
import shutil

import growth_body as growth
from proof_campaign import BINARY, BOUNDARIES, Case, execute
from proof_mini import HEADER
from source_views import ROOT, check_axioms, digest, run, setup, write


def translate(folder, record, case):
    header = folder / HEADER
    header.parent.mkdir(parents=True)
    shutil.copyfile(ROOT / HEADER, header)
    client = case.render("source")
    (folder / "case.cpp").write_text(client)
    record.update(header=digest(header.read_text()), client=digest(client))
    entries = [(HEADER, "Imported", "Theseus.Library.Mini.library", ["--library"]),
               ("case.cpp", "Program", "Probe.program", ["--link", HEADER])]
    for path, module, decl, options in entries:
        target = folder / (module + ".lean")
        args = [os.environ["THESEUS"], "import", path, target.name, "--name", decl, *options]
        run(folder, record, "write-" + module, *args, "--write")
        data = target.read_bytes()
        run(folder, record, "read-" + module, *args)
        if data != target.read_bytes() or record["header"].encode() not in data:
            raise ValueError("unexpected header or altered translation in " + module)
        if module == "Imported":
            if data != (ROOT / growth.relative(growth.LIB, "lean")).read_bytes():
                raise ValueError("installed library source differs from the selected header")
        elif record["client"].encode() not in data:
            raise ValueError("missing client digest")


def verify(folder, record):
    def lean(module, status=0):
        return run(folder, record, module, "lean", "-j1", "-R", ".", "-o", module + ".olean",
                   module + ".lean", status=status)

    if lean("Program").strip():
        raise ValueError("unexpected imported program diagnostics")
    proof = growth.audit()
    (folder / "Probe.lean").write_text(proof)
    record["reports"] = check_axioms(proof, lean("Probe"), "Probe")
    if record["reports"] != 2:
        raise ValueError("incomplete growth reports")
    (folder / "Control.lean").write_text(growth.audit(forbid_shared=True))
    errors = [line for line in lean("Control", 1).splitlines() if "error:" in line]
    if len(errors) != 1 or not errors[0].endswith(
            "Changed source body depends on Theseus.Applications.Rebuild.Scan.leaveFailure"):
        raise ValueError("unexpected result of prohibiting the shared refusal proof")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--edge", type=int, choices=range(len(BOUNDARIES["mini"])), required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    case = Case("mini", *BOUNDARIES["mini"][args.edge])
    folder = args.out.resolve()
    folder.mkdir()
    setup(folder)
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")
    path = os.environ.get("LEAN_PATH") or growth.project_path()
    os.environ["LEAN_PATH"] = str(folder) + os.pathsep + path
    files = [BINARY, folder / "theseus", Path(__file__).resolve(), ROOT / HEADER,
             ROOT / "fuzz/growth_body.py", ROOT / "fuzz/proof_campaign.py", ROOT / "fuzz/proof_mini.py",
             ROOT / "tests/LogicDependencies.lean", ROOT / growth.relative(growth.LIB, "lean"),
             ROOT / "Theseus/Applications/Growth/Iteration.lean", ROOT / "Theseus/Applications/Growth/Append.lean"]

    def inputs():
        return {str(p): sha256(p.read_bytes()).hexdigest() for p in files}

    record = dict(case=asdict(case), spec=case.spec(), inputs=inputs(), installed=path, stage="start")
    try:
        translate(folder, record, case)
        verify(folder, record)
        record["stage"] = "execution"
        execute(folder, record["spec"]["allowed"], record, link=["--link", HEADER])
        if record["inputs"] != inputs():
            raise ValueError("growth inputs changed during the check")
        record["stage"] = "complete"
        print(f"Mini edge {args.edge}, two reports, rejected helper ban, four native results {record['native']}")
    finally:
        write(folder / "record.json", record)


if __name__ == "__main__":
    main()
