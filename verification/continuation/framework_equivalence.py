"""Read-only equivalence panel on previously authenticated development receipts.

A is the authenticated serial reader. No import, elaboration or shell command
is launched. Only a private copy of the first smoke case is mutated.
"""
from copy import deepcopy
from pathlib import Path
import json
import shutil


def rejected(action, message):
    try:
        action()
    except (ValueError, FileNotFoundError) as exc:
        if message in str(exc):
            return message
        raise
    raise ValueError(f"accepted mutation expecting {message}")


def exact_sample(A, info):
    domain = "∀ x : Int, Fits x → Fits (x + 1) → "
    post = '"adjust" [x ↦ x + 1] returns (x + 1)'
    units = info["attempt"]["groups"]["Sample"]
    expected = {
        "Proof": ["provider", f"∀ {{p : Program}}, Header.Linked library p → {domain}cpp_ref p {post}",
                  ["Theseus.Framework.Definition.refSpec", "Theseus.Logic.Source.Updates.inc"], ["Library"]],
        "Caller": ["caller", f"({domain}cpp_ref program {post}) → VerifiedMain program (· = 1) (fun _ => False)",
                   ["Theseus.Logic.RefSpec"], ["Program"]],
    }
    for mod, target in expected.items():
        A.history.same([units[mod][k] for k in ("name", "type", "requires", "closure")],
                       target, f"{mod} interface")
    return expected


def mutations(A, source, dest, evaluate, info):
    """Also check semantic rejection after updating local log and ledger hashes."""
    H = A.history
    orig = A.Tree().snapshot(source)
    shutil.copytree(source, dest, symlinks=True)
    A.check(not any(p.is_symlink() for p in dest.rglob("*")), "indirect smoke receipt")
    H.same(A.Tree().snapshot(dest), orig, "smoke copy")
    H.same(evaluate(dest), A.read(source / "summary.json"), "original first pass")
    cases = A.read(dest / "archive/sources/cases.json")["cases"]
    case, = cases
    results = {}

    def trial(name, reason, change):
        touched = []

        def edit(path, value):
            touched.append(path)
            if value is None:
                path.unlink()
            elif isinstance(value, str):
                path.write_text(value)
            else:
                path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")
        change(edit)
        seal = A.Tree().snapshot(dest)
        A.check(seal != orig, f"unchanged control {name}")
        results[name] = dict(seal=seal, rejection=rejected(lambda: evaluate(dest), reason))
        for path in touched:
            shutil.copy2(source / path.relative_to(dest), path)

    def alter(name, rel, old, new, error, stage=None):
        path = dest / rel

        def change(edit):
            if new is None:
                edit(path, None)
                return
            text = path.read_text()
            A.check(old in text, f"missing mutation target {name}")
            edit(path, text.replace(old, new, 1))
            if not stage:
                return
            folder = path.parent
            stages = folder / "stages.json"
            rows = A.read(stages)
            row, = (r for r in rows if r["stage"] == stage)
            row["artifact" if stage == "import" else "log"] = A.digest(path)
            if stage == "import":
                row["bytes"] = path.stat().st_size
            edit(stages, rows)
            summary = dest / "summary.json"
            report = A.read(summary)
            record, = (r for r in report["records"] if r["module"] == folder.name)
            record["ledger"] = A.digest(stages)
            edit(summary, report)
            if folder.name == "Wrong":
                g = info["attempt"]["groups"]["Sample"]["Wrong"]
                job, = H.E.commands("Wrong", g)
                H.same(H.E.stage_result(row, job, folder, g, case),
                       "unexpected control outcome", "diagnostic classifier")
        trial(name, error, change)

    audit = "Sample/Caller/audit.log"
    alter("axiom", audit, "propext", "sorryAx", "unexpected axiom in Stress.caller", "audit")
    alter("theorem", audit, "Stress.caller", "Stress.other", "missing or unexpected audit entries", "audit")
    for name, diagnostic in (("typed", "error(lean.unknownIdentifier):"), ("double", "error:")):
        alter(name, "Sample/Wrong/proof.log", "error: unsolved goals",
              f"{diagnostic} extra\nerror: unsolved goals", "changed proof summary", "proof")
    alter("wrong-goal", "Sample/Wrong/proof.log", "Int.ofNat 2", "Int.ofNat 1",
          "changed proof summary", "proof")
    alter("translation", "Sample/Library/Library.lean", "-- adjust.hpp SHA256 ",
          "-- adjust.hpp STALE! ", "stale adjust.hpp", "import")
    alter("definition", "archive/sources/Sample/adjust.hpp", "++x", "--x", "changed frozen attempt")
    alter("dependency", "Sample/Caller/Inspect.lean", "Theseus.Logic.RefSpec",
          "Theseus.Logic.OutcomeOf", "changed evidence")
    alter("missing", "Sample/Proof/Proof.olean", None, None, "Proof.olean")
    alter("kernel", "Sample/Caller/stages.json", '"leanchecker"', '"missing-checker"', "changed command")

    def summary(edit, duplicate):
        path = dest / "summary.json"
        report = A.read(path)
        rows = report["records"]
        if duplicate:
            rows.append(rows[0])
        else:
            next(r for r in rows if r["module"] == "Caller")["automatic"] = 1
        rejected(lambda: A.plan.evaluation_claims("first", report),
                 "control group count" if duplicate else "wrong control result")
        edit(path, report)

    for key in ("duplicate", "false-credit"):
        trial(key, "changed proof summary", lambda edit: summary(edit, key == "duplicate"))
    H.same(A.Tree().snapshot(dest), orig, "restored smoke case")
    H.same(evaluate(dest), A.read(source / "summary.json"), "restored results")
    return results


def panel(A, original, work):
    """Use only after the serial prefix, reader origins and original path were validated."""
    original = Path(original).resolve(strict=True)
    work = Path(work).absolute()
    A.check(work.resolve() == work and not work.is_relative_to(original)
            and not original.is_relative_to(work), "private control root required")
    work.mkdir(parents=True, exist_ok=True)
    A.check(not any(work.iterdir()), "nonempty control root")
    H = A.history
    success = [r for r in A.read(original / "ledger.json")["attempts"] if r["status"] == "ok"]
    A.check(len(success) in (28, 32, 38), "wrong prefix length")
    H.same([r["stage"] for r in success], list(A.plan.STAGES[:len(success)]), "original prefix")
    record = success[7]
    A.check(record["path"] == "007-evaluation-controls", "wrong development receipt")
    done = {r["stage"]: original / r["path"] for r in success[:7]}
    stage = A.Step(original, record, done, replay=True)
    H.same(A.Tree().snapshot(stage.out), record["seal"], "development seal")
    totals = stage.execute("evaluation-controls")
    H.same(totals, record["result"], "original control results")
    bad = deepcopy(record)
    bad["commands"][0]["code"] = 1
    command = rejected(lambda: A.Step(original, bad, done, replay=True).execute("evaluation-controls"),
                       "failed or changed command")
    smoke = stage.out / "smoke"
    info = A.read(smoke / "first/inputs.json")

    def evaluate(folder):
        # Step already reconstructed this exact engine from the frozen v1 sources and CLI.
        return H.evaluate(folder, stage.src, done["v1-build"] / "theseus", expected=info["engine"])

    reports = {}
    for label in ("first", "negative", "rejected", "assisted", "recheck", "interfaces"):
        folder = stage.out / "interfaces/results" if label == "interfaces" else smoke / label
        report = evaluate(folder)
        H.same(A.plan.evaluation_claims(label, report), totals["reports"][label], label)
        reports[label] = dict(summary=A.digest(folder / "summary.json"), inputs=A.digest(folder / "inputs.json"),
                              residuals=sum(r["residuals"] for r in report["records"]))
    for rel, text in (("negative/Sample/Proof/proof.log", "⊢ x + 1 = x + 2"),
                      ("negative/Sample/Witness/audit.log", "True = OutcomeOf program (Outcome.normal 1)"),
                      ("rejected/Sample/Caller/audit.log", "import implementation or witness module Proof")):
        A.check(text in (smoke / rel).read_text(), f"lost diagnostic {rel}")
    rejected_groups = A.read(smoke / "rejected/inputs.json")["attempt"]["groups"]["Sample"]
    H.same([rejected_groups[m]["closure"] for m in ("Bridge", "Caller")],
           [["Library", "Proof"], ["Bridge", "Library", "Program", "Proof"]], "hidden provider closure")
    signature = exact_sample(A, info)
    changes = mutations(A, smoke / "first", work / "first", evaluate, info)
    return dict(seal=record["seal"], controls=totals, evidence=reports,
                sample=signature, bad_command=command, mutations=changes)
