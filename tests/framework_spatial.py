"""Focused generated write, real link, independent witness and spatial audit."""
from argparse import ArgumentParser
from pathlib import Path
import json
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fuzz"))
import borrowed
from source_views import check_axioms, digest, lean, run, setup, translate, write


def require(ok, message):
    if not ok:
        raise ValueError(message)


def adapter(case, duplicate=False):
    code = case.proof(duplicate)
    require(code.count("  cpp_step\n") == 1, "unrecognized generated body")
    imports = "import Theseus.Framework.SpatialPlan\nimport Theseus.Framework.Inspect"
    tactic = ("  cpp_reserve_write\n" if duplicate else
              "  cpp_inspect\n    | cpp_replay_at [] => cpp_reserve_write\n")
    return code.replace("import Theseus.Framework.Store", imports).replace("  cpp_step\n", tactic)


def exercise(work):
    # Use one published edge with a dynamic index. No fresh draw or tuning.
    case = borrowed.EDGES[1]
    require(case == borrowed.Case(1, 1, 2, 0, 31), "development edge changed")
    folder = work / "borrow"
    folder.mkdir()
    header, caller = case.source()
    (folder / "adjust.hpp").write_text(header)
    (folder / "case.cpp").write_text(caller)
    record = dict(input=case, header_sha256=digest(header), caller_sha256=digest(caller),
                  generator=digest(Path(borrowed.__file__).read_text()),
                  adapter=digest(Path(__file__).read_text()), stage="selected")
    write(folder / "input.json", record)
    try:
        translate(folder, record, None, declarations=True)
        lean(folder, record, "Library")
        # Select the real declaration and child before generating the adapter.
        preflight = """import Library
import Theseus.Framework.Occurrence
import Theseus.Framework.Store
open Theseus Theseus.Framework
namespace Views
def selected := cpp_select% (select library_declarations (.free "edit") "void (int *, int, int)")
def site := cpp_select% (selected.position 0)
def source : Occurrence.At library ⟨``selected,[0]⟩ selected.key selected.signature 0
    (.stmt site.statement) := ⟨selected,rfl,rfl,rfl,rfl⟩
#print axioms source
end Views
"""
        require(check_axioms(preflight, lean(folder, record, "Preflight", preflight), "Views") == 1,
                "missing selected definition")
        record["preflight"] = digest(preflight)
        for module, script in (("Direct", case.proof()), ("Body", adapter(case))):
            text = "set_option theseus.traceSpatial true\n" if module == "Body" else ""
            code = script.replace("namespace Views\n", text + "namespace Views\n")
            record[module] = digest(code)
            log = lean(folder, record, module, code)
            if module == "Body":
                trace, inspection = [json.loads(x) for x in log.splitlines() if x.startswith("{")]
                step, = inspection["trials"]
                before = step["before"]
                require(step["committed"] and not inspection["remaining"] and
                        step["proof"]["head"] == "Theseus.Framework.Statement.framedAssign" and
                        before["details"]["role"] == "indexed statement" and
                        before["first"] == "adjust.hpp:10:5" and before["last"] == "adjust.hpp:10:20",
                        "wrong statement or proof edge")
                require(trace["extract"]["recipe"]["constants"] ==
                        ["Theseus.Logic.Indexed.slice.focus"], "wrong extraction rule")
                require(trace["restore"]["total"] ==
                        trace["extract"]["tried"] + trace["restore"]["tried"] <= 256,
                        "store attempt budget was reset")
                require("consume" in json.dumps(trace["restore"]["recipe"]),
                        "restoration token missing")
        error = lean(folder, record, "Duplicate", adapter(case, True), status=1)
        line, text = next((i, s) for i, s in enumerate(header.splitlines(), 1) if " = " in s)
        site = f"adjust.hpp:{line}:{len(text) - len(text.lstrip()) + 1}"
        diagnostic = " ".join(error.split())
        require(error.count("error:") == 1 and all(
            s in diagnostic for s in ("store restoration", "F ∗ F", site)), error[:900])
        record["rejected"] = site
        lean(folder, record, "Program")
        lean(folder, record, "Link", borrowed.LINK)
        # The prediction enters the independent execution witness only.
        answer, = case.predict()["allowed"]
        lean(folder, record, "Evidence", borrowed.evidence(answer))
        audit = borrowed.audit(case)
        require(check_axioms(audit, lean(folder, record, "Audit", audit), "Views") == 4,
                "incomplete audit")
        env = dict(os.environ, LEAN_PATH=str(folder))
        # The direct control exports the same declaration names. Replay it separately.
        old = run(folder, record, "direct-kernel", "lake", "env", "leanchecker", "-v",
                  "Direct", env=env)
        require(old.splitlines() == ["replaying Direct"], "direct replay")
        modules = ["Library", "Preflight", "Program", "Body", "Link", "Evidence", "Audit"]
        replay = run(folder, record, "kernel", "lake", "env", "leanchecker", "-v", *modules,
                     env=env)
        require(sorted(replay.splitlines()) == sorted(f"replaying {m}" for m in modules),
                "kernel acknowledgements changed")
        record.update(stage="complete", replay=modules)
    finally:
        write(folder / "record.json", record)
    print(f"Passed dynamic borrow at {site}, duplicate frame rejected, {len(modules)} modules replayed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    out = parser.parse_args().out.resolve()
    out.mkdir()
    setup(out)
    exercise(out)
