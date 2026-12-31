"""Source checked guard effects, destructive loops and residual replay."""
from collections import Counter
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from framework_conditions import ROOT, FIX, messages, residuals, screen
from library_imports import check_header
from source_views import check_axioms, lean, run

LABELS = ("phase initiation footprint initialValue initialCost room guard body "
          "preservation frame progress result cost exit cleanup finalCost").split()
KINDS = ("footprint initiation footprint preservation cost cost guard body "
         "preservation footprint progress preservation cost exit cleanup cost").split()


def check_headers(folder, record):
    for lib, src, more in (
        ("IntList", "int_list", []),
        ("Search", "search", ["--include", "examples/library", "--instantiate",
                              "examples/library/search_selection.cpp"]),
    ):
        path = folder / f"{lib}.lean"
        run(ROOT, record, "check-" + lib, os.environ["THESEUS"], "import",
            f"examples/library/{src}.hpp", path, "--name", f"Theseus.Library.{lib}.library",
            "--library", *more, "--write")
        check_header(ROOT / "Theseus", lib, path.read_text())


def audit():
    return """import WhileSearch
import WhileDrain
import Theseus.ProofAudit
open Lean Theseus Theseus.Logic Theseus.ProofAudit
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let selected := [`Theseus.Applications.Seek.Selected,`Theseus.Applications.Seek.SelectedAt,
    `Theseus.Applications.Seek.Sites,`Theseus.Applications.Seek.Fields,
    `Theseus.Applications.Seek.Session,`Theseus.Applications.Seek.Traversal,
    `Theseus.Library.Search.Model,`Theseus.Library.Search.Public,`Theseus.Library.Search.RangeLayout,
    `Theseus.Library.Search.Syntax,`Theseus.Library.Search.Library,`Theseus.Library.Search.Cost,
    `Theseus.Library.Search.Window,`Theseus.Library.Search.CursorState,`Theseus.Library.Search.Bindings]
  let physical := [`Theseus.Applications.ChainAccess,`Theseus.Library.IntList.Library,
    `Theseus.Library.IntList.Public,`Theseus.Library.IntList.Model,`Theseus.Library.IntList.Action,
    `Theseus.Library.IntList.Automatic,`Theseus.Library.IntList.Contract,`Theseus.Library.IntList.Layout,
    `Theseus.Library.IntList.Reach,`Theseus.Library.IntList.Ownership,`Theseus.Library.IntList.Representation,
    `Theseus.Library.IntList.Exchange,`Theseus.Library.IntList.Physical,`Theseus.Library.IntList.View,
    `Theseus.Library.IntList.Environment,`Theseus.Library.IntList.Retire,`Theseus.Library.IntList.Delete,
    `Theseus.Library.IntList.Extension,`Theseus.Library.IntList.Detach,`Theseus.Library.IntList.Removal,
    `Theseus.Library.IntList.Turn,`Theseus.Library.IntList.Drain,`Theseus.Library.IntList.Effects]
  let specific := header.moduleNames.toList.filter fun m =>
    [`Theseus.Applications,`Theseus.Library.IntList,`Theseus.Library.Search].any (·.isPrefixOf m)
  importBarrier [`WhileSearch] (`WhileDrain :: specific.filter (!selected.contains ·))
  importBarrier [`WhileDrain] (`WhileSearch :: specific.filter (!physical.contains ·))
  importBarrier [`Theseus.Framework.WhileMode] specific
  let ban := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,
    `Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,
    ``Applications.Seek.Operations.next,``Applications.Seek.Operations.traverse]
  for name in header.moduleNames, data in header.moduleData do
    if [`WhileSearch,`WhileDrain,`Theseus.Framework.WhileVC].contains name then
      audit s!"all {name}" (data.constants.toList.map (·.name)) ban []
  let core := [``Framework.VC.Plan.run,``Framework.While.account,``Step]
  audit "scan" [``WhileSearch.scan] ban (core ++
    [``Library.Search.library,``Framework.Definition.position,``Framework.Guard.inBlock,
     ``Applications.Seek.Operations.inspect,``Applications.Seek.Operations.increment,
     ``Applications.Seek.Operations.stop,``Applications.Seek.Operations.leave])
  audit "reclamation" [``WhileDrain.clear] ban (core ++
    [``Library.IntList.library,``Framework.VC.loopSite,``Framework.NullTest.nonempty,
     ``Framework.Flow.withPointer,``Library.IntList.NodeAt.delete,
     ``Library.IntList.Ready.detach_guard,``Library.IntList.Ready.dead])
namespace Theseus
#print axioms Framework.VC.Plan.run
end Theseus
namespace WhileSearch
#print axioms scan
end WhileSearch
namespace WhileDrain
#print axioms clear
end WhileDrain
"""


def positive(folder, record, module, source, header, guard, body):
    screen(source)
    output = lean(folder, record, module, source)
    rows = messages(output)
    generated, = [r for r in rows if "generated" in r]
    summary, = [r for r in rows if r.get("schema") == 1]
    if (generated["rule"] != "Theseus.Framework.VC.Plan.run" or generated["generated"] != 16
            or summary["remaining"] != 16):
        raise ValueError(f"missing generated conditions for {module}")
    proofs = [r for r in rows if "attempt" in r]
    counts = Counter()
    for goal, proof, label, kind in zip(summary["obligations"], proofs, LABELS, KINDS, strict=True):
        label_id = f"while.{label}"
        if (proof["attempt"] != label_id or goal["id"] != label_id or proof["class"] != kind
                or goal["class"] != kind or goal["rule"] != generated["rule"] or
                not goal["assumptions"] or not goal["goal"] or not goal["required"]
                or "remaining slots" not in goal["resources"] or "footprint" not in goal["resources"]):
            raise ValueError(f"incomplete VC metadata {module} {label}")
        expected = ((guard[0], body[1]) if label in LABELS[:6] else
                    guard if label in ("guard", "exit", "cleanup", "finalCost") else body)
        start, end = (f"examples/library/{header}.hpp:{point}" for point in expected)
        if goal["span"] != dict(first=start, last=end):
            raise ValueError(f"stale source span {module} {label} {goal['span']}")
        counts["attempted"] += 1
        counts["closed" if proof["closed"] else "assisted"] += 1
    record[module] = dict(counts)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"ambiguous control {old}")
    return text.replace(old, new)


def reject(folder, record, name, text, kind, fragment, replay=None):
    namespace = text.strip().splitlines()[-1]
    action = "  cpp_report" if replay is None else (
        f'  cpp_replay "{replay}" => skip\n  cpp_goal "{replay}"\n  cpp_report "{replay}"')
    text = replace_once(text, "  cpp_report\n", "")
    text = replace_once(text, "\n" + namespace, "\n" + action + "\n" + namespace)
    screen(text)
    output = lean(folder, record, name, text, status=1)
    errors = [line for line in output.splitlines() if "error" in line]
    if not errors or any("error: unsolved goals" not in line for line in errors):
        raise ValueError(f"unexpected failure {name} {errors[:3]}")
    summary, = [r for r in messages(output) if r.get("schema") == 1]
    row, = residuals(output)
    if (summary["remaining"] != 1 or not row["id"].startswith("while." + kind)
            or row["class"] != kind or fragment not in row["goal"] or not row["span"]["first"]
            or not row["assumptions"] or not row["resources"] or not row["required"]):
        raise ValueError(f"missing {name} rejection {row}")
    record.setdefault("rejected", {})[name] = row
    return row


def negative(folder, record, scan, drain):
    formula = "a.paid + a.pending.length = cap"
    preserve = "    simp only [count,List.length_cons] at tracked ⊢\n    omega"
    finish = "      simp only [count,List.length_nil,Nat.add_zero] at tracked\n      rw [tracked]"
    weak = replace_once(drain, formula, "True")
    weak = replace_once(weak, "⟨Nat.zero_add _,rfl⟩", "⟨trivial,rfl⟩")
    weak = replace_once(weak, preserve, "    trivial")
    exit_branch = """    cases ys with
    | cons => contradiction
    | nil =>
      have tracked := seen.holds.1
      change shell u s r = shell u s xs.length"""
    weak = replace_once(weak, exit_branch + "\n" + finish, """    cases ys
    case cons => contradiction
    change shell u s r = shell u s xs.length
    apply congrArg (shell u s)""")
    first = reject(folder, record, "MissingCount", weak, "exit", "r = xs.length")
    again = reject(folder, record, "ReplayCount", weak, "exit", "r = xs.length", first["id"])
    if first != again:
        raise ValueError("unstable named replay")
    wrong = replace_once(drain, formula, formula + " ∧ a.paid = 0")
    wrong = replace_once(wrong, "⟨Nat.zero_add _,rfl⟩", "⟨⟨Nat.zero_add _,rfl⟩,rfl⟩")
    wrong = replace_once(wrong, preserve, preserve.replace("    omega", "    refine ⟨by omega,?_⟩"))
    wrong = replace_once(wrong, "rw [tracked]", "rw [tracked.1]")
    reject(folder, record, "WrongCount", wrong, "preservation", "+ 1 = 0")
    rank = replace_once(scan, "rank a := a.2.length", "rank _ := 0")
    rank = replace_once(rank, "exact Nat.lt_succ_self _", "change (0:Nat) < 0")
    reject(folder, record, "StuckRank", rank, "progress", "0 < 0")
    cost = replace_once(scan, """    cases step with
    | skip _ _ _ _ miss =>
      simp only [search,Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega""", """    cases step
    simp only [search,Method.padded_size,ops.size,tests]""")
    reject(folder, record, "MissingCharge", cost, "cost", "if")


def verify(folder, record):
    for name in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (folder / name).symlink_to(ROOT / name)
    check_headers(folder, record)
    scan = (FIX / "WhileSearch.lean").read_text()
    drain = (FIX / "WhileDrain.lean").read_text()
    negative(folder, record, scan, drain)
    positive(folder, record, "WhileSearch", scan, "search", ("31:12", "31:32"), ("31:39", "31:41"))
    positive(folder, record, "WhileDrain", drain, "int_list", ("38:12", "38:20"), ("39:27", "41:14"))
    code = audit()
    output = lean(folder, record, "Check", code)
    for namespace in ("Theseus", "WhileSearch", "WhileDrain"):
        body = code.split("namespace " + namespace + "\n")[1].split("end " + namespace)[0]
        report = "\n".join(line for line in output.splitlines() if line.startswith("'" + namespace + "."))
        if check_axioms(body, report, namespace) != 1:
            raise ValueError("missing while-loop audit")


if __name__ == "__main__":
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    with TemporaryDirectory() as tmp:
        record = {}
        verify(Path(tmp), record)
        print("While checks", record["WhileSearch"], record["WhileDrain"], list(record["rejected"]))
