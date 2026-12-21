"""Read the Phase 11 probe panel, parent observations and focused replay together."""
import argparse
import json
from pathlib import Path
import re
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diagnostics as d
from diagnostics import require

SITES = d.ROOT / "tests/framework/diagnostics"
AUDIT = "02594a93a42ba17dd1913deb1bc67a2df72b10fef7a7608f659960b25e6f49e0"
PARENTS = "09c98861f44a12543bd36da5768d7ab24e2ea8c131b6760f17b1e75c30b364d8"
METER = "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33"
SUPPORT = ["tests.framework.diagnostics.Probe", "tests.framework.diagnostics.Site", "Moved"]
ROOT = "Theseus.Tests.Diagnostics."


def difference(src, kinds):
    # Only for these pinned, single-command probes. Each changed premise
    # is an outer arrow without a nested arrow in that premise.
    claims = re.findall(r"^#cpp_probe_vc site : (.*?)(?=\n\S|\Z)", src, re.S | re.M)
    require(len(claims) == 3, "expected three probes")
    plain = [" ".join(t.split()) for t in claims]
    complete = plain[2]
    require(complete == plain[kinds.index(d.ABSENT)], "changed rule-free claim")
    weak = plain[kinds.index(d.MISSING)]
    changes = []
    for m in re.finditer(r" → ", complete):
        end = m.start()
        # A comma can also belong to a record, pair or address. Only
        # accept a cut reproducing the entire weaker statement.
        for start in re.finditer(r"(?:,|→) ", complete[:end]):
            if complete[:start.end()] + complete[m.end():] == weak:
                changes.append(complete[start.end():end])
    require(len(changes) == 1 and "→" not in changes[0], "expected one missing premise")
    return changes[0]


def read(folder, controls=False):
    cases = d.review()
    review = d.check(cases, d.logs(folder / "logs"))
    script = d.ROOT / "scripts/framework_measure.py"
    require(d.sha(script.read_bytes()) == METER, "changed project meter")
    meter = runpy.run_path(str(script))
    require(d.sha((SITES / "DiagnosticAudit.lean").read_bytes()) == AUDIT, "changed parent observer")
    parent_bytes = d.read(folder / "parents.log", 65536)
    require(d.sha(parent_bytes) == PARENTS, "changed parent observations")
    parents = [json.loads(line) for line in parent_bytes.splitlines()]
    replay = d.read(folder / "focus.log", 4096).decode().splitlines()
    modules = SUPPORT + d.MODULES + ["DiagnosticAudit"]
    require(sorted(replay) == sorted("replaying " + m for m in modules), "module acknowledgement")
    rows = []
    for case, proof in zip(cases, parents, strict=True):
        name = case["module"]
        require(proof["part"] == name and proof["parent"] == ROOT + name + ".repaired"
                and proof["rule"] == case["rule"] and proof["site"] == case["site"], "parent identity")
        src = (SITES / (name + ".lean")).read_text()
        kinds = [k for k, _ in case["first"]]
        change = difference(src, kinds)
        n = len(meter["WORD"].findall(change + " →"))
        rows.append(dict(task=case["task"], restoredInput=change, premiseAndArrowTokens=n,
                         registration=case["rule"], parent=proof))
        if controls:
            parts = src.split("#cpp_probe_vc site : ")
            def mutate(indices, replacement):
                changed = parts.copy()
                for i in indices:
                    changed[i] = changed[i].replace(change + " →", replacement, 1)
                    require(changed[i] != parts[i], "no change at " + name)
                return "#cpp_probe_vc site : ".join(changed)

            # Change only the closing probe, then remove two premises
            # together instead of the prescribed single premise.
            both = [1 + kinds.index(d.ABSENT), 3]
            for bad in (mutate([3], "False →"), mutate(both, change + " → False →")):
                try:
                    difference(bad, kinds)
                except ValueError:
                    continue
                raise ValueError("accepted changed mutation at " + name)
    return dict(review=review, observationSha256=PARENTS, acknowledgements=len(replay),
                panel=rows[:-1], supplement=rows[-1], mutationControls=2*len(rows) if controls else 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel", type=Path)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    try:
        print(json.dumps(read(args.panel, args.controls), ensure_ascii=False, indent=2))
    except (OSError, ValueError) as error:
        parser.error(str(error))
