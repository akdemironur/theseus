"""Exercise complete and broken #print axioms output without running Lean."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from axiom_report import check_axioms

SOURCE = "#print axioms check\n#print axioms trivial\n"
FIRST = "'Theseus.check' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
LAST = "'Theseus.trivial' does not depend on any axioms\n"


def rejected(report, reason):
    try:
        check_axioms(SOURCE, report, "Theseus")
    except ValueError as error:
        if reason in str(error):
            return
        raise
    raise AssertionError("accepted an invalid audit report")


if check_axioms(SOURCE, FIRST + LAST, "Theseus") != 2:
    raise AssertionError("incomplete inventory")
if check_axioms(SOURCE, (FIRST + LAST).replace("Theseus.", "Campaign.").replace(",\n", ","),
                "Campaign") != 2:
    raise AssertionError("incomplete generated inventory")
rejected(FIRST, "missing")
rejected(LAST + FIRST[:-2], "incomplete")
rejected(FIRST.replace("Quot.sound", "other") + LAST, "unexpected axiom")
rejected(FIRST.replace("Theseus.", "Campaign.") + LAST, "unexpected audited")
rejected(FIRST.replace("propext", "propext]") + LAST, "malformed")
print("Checked wrapped Lean reports and five axiom audit controls")
