"""The same two edited parents as the command-cost comparison, now as Lake modules."""
from pathlib import Path
import sys
from textwrap import indent

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "choice"))
import observer
import probe
from probe import ROOT, SRC, CASES, require
sys.path.insert(0, str(HERE.parent / "editor"))
import snapshots

TESTS = ROOT / "tests/framework"
EXPORT = TESTS / "proofdata-export/Export.lean"
OBS = TESTS / "observation"
NAMES = ("MeasuredCount", "MeasuredReset")
LIB = Path(".lake/build/lib/lean")
TOML = '''name = "theseusEdit"
moreLeanArgs = ["-j1", "-DElab.async=false"]

[[lean_lib]]
name = "EditInputs"

[[lean_lib]]
name = "MeasuredCount"

[[lean_lib]]
name = "MeasuredReset"
'''


def original(case):
    side, _, _, cfg, _, _, _ = CASES[case]
    now = (SRC / f"Receipt{case}.lean").read_text()
    ref = (TESTS / f"edits/Reuse{case}.lean").read_text()
    original = snapshots.original(side, now, ref)
    name = case.lower()
    text = snapshots.once(original, f'def external := cpp_receipt% "{name}.json"',
                          f'def external : File := resolve_file% ReceiptCases.{name} {cfg} plan')
    # Keep the abstract getter proof inside the independent observer declaration.
    # Nothing here is a new top-level helper for the parent or the observer.
    carry = "carry" + side
    method = "Accumulator.getDef Accumulator.valueDef" if side == "A" else "oldB OwnerDestroy.ptrB"
    raw = (OBS / "OldGetter.lean").read_text().split("theorem " + carry, 1)[1].split("\n\n", 1)[0]
    _, body = raw.split(" := by\n")
    require(text.count(body) == 1, "different original getter")
    return snapshots.once(text, body, indent("let " + carry + raw, "  ") +
                          f"\n  exact {carry} {method} sel")


def version(case, arm):
    if arm == "original":
        body = original(case)
    else:
        require(arm in ("direct", "subproof"), "unknown arm")
        if arm == "direct":
            text = probe.generate(case, "resolve")
            require(text.startswith("import Measured\n"), "unexpected direct reader")
            body = text.removeprefix("import Measured\n")
        else:
            body = observer.source(case, arm).removeprefix("import GetterData\n")
        require(body.count("cost_theorem ") == 2, "parent or observer missing")
    require(body.startswith("import ReceiptProfiles\n"), "different proof imports")
    return "import EditInputs\nimport GetterData\n" + body


def exporter(case):
    # Preserve the existing binder, use, closure and failed-mutation checks.
    text = EXPORT.read_text()
    for mod in CASES:
        text = snapshots.once(text, "`Receipt" + mod + ",", "`Measured" + mod + ",")
    ns = CASES[case][4]
    return ("import Measured" + case + "\n" + text + "\n" +
            f'run_meta IO.FS.withFile "{case.lower()}.json" .writeNew fun h => '
            f'h.putStr {ns}.external.render\n')
