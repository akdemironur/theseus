#!/usr/bin/env python3
"""Opt-in Ephyra checks for open array destruction and Iris ticket retirement."""

import argparse
from dataclasses import asdict
import os
from pathlib import Path
from tempfile import mkdtemp

from source_views import ROOT, setup, translate, lean, run, write, digest, check_axioms
from proof_campaign import draws, stream, Case, execute, BINARY, checked


def model(c):
    if c.family != "dynamic" or not (0 <= c.shape < 12 and 0 <= c.n <= 240 and 0 <= c.k <= 5):
        raise ValueError(c)
    # The empty case observes the untouched sentinel, never an element.
    index = c.shape % c.k if c.k else None
    result = c.n + index if index is not None else c.n + 6
    return dict(allowed=[result], index=index,
                events=[["acquire", "array", c.k], ["release", "array", c.k], ["boundary", 0]])


def render(c):
    s, n, k = c.shape, c.n, c.k
    prefix = "inline int before(int x) { return x; }\n" if s & 2 else ""
    header = prefix + "\n" * (s // 4) + """struct Samples {
  int *data;
  ~Samples() noexcept { delete[] data; }
};
"""
    owner, out = f"owner{n}", f"out{s}"
    items = ",".join(str(i) for i in range(n, n+k))
    read = f"{owner}.data[{s%k}]" if k else out
    observe = f"    return {read};\n" if s & 1 else (f"    {out} = {read};\n" if k else "")
    tail = "" if s & 1 else f"  return {out};\n"
    source = f"""#include "adjust.hpp"
int main() {{
  int {out} = {n+6};
  {{
    Samples {owner}{{new int[{k}]{{{items}}}}};
{observe}  }}
{tail}}}
"""
    return header, source


BODY = """import Theseus.Framework.FieldMode
import Theseus.Framework.Discharge
import Library
namespace Campaign
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Views

def samples (id : String) (root member : Nat) : Library.OneField.Site :=
  ⟨"Samples",id,(cpp_select% (field library_declarations "Samples" "data")).field.id,root,member⟩
def destructor := cpp_select% (select library_declarations (.destructor "Samples"))

theorem dispose {p : Program} {m : Memory} {id : String} {root member n : Nat} {q : Option Nat}
    (link : Header.Linked library p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress q)))
    (target : Disposable m true .int n q) (room : m.blocks.size + 1 ≤ 2^31) :
    let t := samples id root member
    let out := ScalarMember.result m t (.ptr .int) (.ptr (baseAddress q)) q
    Dispose p destructor.key (.loc t.loc) m out [.entered ⟨t.loc,0,destructor.key⟩] ∧
    Expired m out 1 (fun j => ScalarMember.owns t j ∨ q = some j) := by
  intro t out
  refine ⟨?_,live.discharge target⟩
  apply ScalarMember.finalizer (destructor.link link) live target rfl rfl rfl room
  have cell := live.enter
  have active := live.retained target
  repeat' cpp_field_step
"""

WRONG = BODY.replace("Disposable m true .int n", "Disposable m false .int 1").replace(
    "member n : Nat", "member : Nat") + "end Campaign\n"

RULE = """open Iris Iris.BI
local bi (IProp CppGF)

theorem retire {p : Program} {m : Memory} {id : String} {root member n : Nat} {q : Option Nat}
    {γ : GName} {xs : Batch} {k : Code} {vs : Stack}
    (link : Header.Linked library p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress q)))
    (target : Disposable m true .int n q) (room : m.blocks.size + 1 ≤ 2^31)
    (covers : Covers m xs (fun j => ScalarMember.owns (samples id root member) j ∨ q = some j)) :
    let t := samples id root member
    Rule γ p (.live (.destroy destructor.key (.loc t.loc) :: k) vs m) m (tickets γ xs) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [.entered ⟨t.loc,0,destructor.key⟩] ∧
        Expired m out 1 (fun j => ScalarMember.owns t j ∨ q = some j)⌝)) := by
  intro t
  have h := dispose link live target room
  refine Expired.revoke h.1 h.2 live.cell.runtime covers (BIBase.Entails.refl _) ?_
  iintro _
  ipureintro
  exact ⟨rfl,rfl,h.2⟩
end Campaign
"""

EXCLUSION = """
theorem disjoint {m : Memory} {j n : Nat} (array : Disposable m true .int n (some j)) :
    ¬ Disposable m false .int 1 (some j) := by
  intro single
  obtain ⟨_,a,_⟩ := array j rfl
  obtain ⟨_,b,_⟩ := single j rfl
  cases Option.some.inj (Option.some.inj (a.present.symm.trans b.present))
  cases a.storage.symm.trans b.storage

-- An array still has a storage key when its extent is zero.
theorem missingOwner {m : Memory} {xs : Batch} {j n : Nat} {s : Library.OneField.Site}
    (target : Disposable m true .int n (some j)) (missing : ownerKey j ∉ xs.map Prod.fst) :
    ¬ Covers m xs (fun i => ScalarMember.owns s i ∨ some j = some i) := by
  intro covers
  obtain ⟨_,allocation,_⟩ := target j rfl
  exact missing (covers _ _ (Valid.allocation allocation) (.inr rfl))

-- Omitting the array from the retirement set would frame it through deletion.
theorem omittedRelease {p : Program} {m : Memory} {id : String} {root member n j : Nat}
    (link : Header.Linked library p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress (some j))))
    (target : Disposable m true .int n (some j)) (room : m.blocks.size + 1 ≤ 2^31) :
    let t := samples id root member
    let out := ScalarMember.result m t (.ptr .int) (.ptr (baseAddress (some j))) (some j)
    ¬ Expired m out 1 (ScalarMember.owns t) := by
  intro t out short
  obtain ⟨_,allocation,_⟩ := target j rfl
  have bound := (Array.getElem?_eq_some_iff.mp allocation.present).choose
  have kept := short.other j bound (fun owned => live.excludes target owned rfl)
  have gone := (dispose link live target room).2.expired j (.inr rfl)
  cases Option.some.inj (gone.symm.trans (kept.trans allocation.present))

"""

OPEN = """import Body
namespace Campaign
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Views
"""

MISSING_OWNER = OPEN + """open Iris Iris.BI
local bi (IProp CppGF)

example {p : Program} {m : Memory} {id : String} {root member n j : Nat}
    {γ : GName} {xs : Batch} {k : Code} {vs : Stack}
    (link : Header.Linked library p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress (some j))))
    (target : Disposable m true .int n (some j)) (room : m.blocks.size + 1 ≤ 2^31)
    (full : Covers m ((ownerKey j, .owner (.dynamic true) .int n) :: xs)
      (fun i => ScalarMember.owns (samples id root member) i ∨ some j = some i))
    (missing : ownerKey j ∉ xs.map Prod.fst) :
    let t := samples id root member
    Rule γ p (.live (.destroy destructor.key (.loc t.loc) :: k) vs m) m (tickets γ xs) k vs
      (fun e out w => iprop(⌜e = .fall ∧ w = [.entered ⟨t.loc,0,destructor.key⟩] ∧
        Expired m out 1 (fun i => ScalarMember.owns t i ∨ some j = some i)⌝)) := by
  intro t
  refine retire link live target room ?_
  assumption
end Campaign
"""

OMITTED_RELEASE = OPEN + """
example {p : Program} {m : Memory} {id : String} {root member n j : Nat}
    (link : Header.Linked library p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress (some j))))
    (target : Disposable m true .int n (some j)) (room : m.blocks.size + 1 ≤ 2^31) :
    let t := samples id root member
    let out := ScalarMember.result m t (.ptr .int) (.ptr (baseAddress (some j))) (some j)
    Dispose p destructor.key (.loc t.loc) m out [.entered ⟨t.loc,0,destructor.key⟩] ∧
    Expired m out 1 (ScalarMember.owns t) := by
  intro t out
  obtain ⟨path,inventory⟩ := dispose link live target room
  refine ⟨path,?_⟩
  assumption
end Campaign
"""

OWNERSHIP_CONTROLS = {"MissingOwner": MISSING_OWNER, "OmittedRelease": OMITTED_RELEASE}


def check_control(module, log):
    line = OWNERSHIP_CONTROLS[module].splitlines().index("  assumption") + 1
    diagnostic = f"{module}.lean:{line}:2: error: Tactic `assumption` failed"
    inventory = "fun j_1 => ScalarMember.owns (samples id root member) j_1 ∨ some j = some j_1"
    if module == "MissingOwner":
        context = ("full : Covers m ((ownerKey j, Entry.owner (Storage.dynamic true) Ty.int n) :: xs) "
                   "fun i => ScalarMember.owns (samples id root member) i ∨ some j = some i "
                   "missing : ¬ownerKey j ∈ List.map Prod.fst xs")
        goal = "⊢ Covers m xs " + inventory
    else:
        context = ("inventory : Expired m (ScalarMember.result m (samples id root member) Ty.int.ptr "
                   "(Value.ptr (baseAddress (some j))) (some j)) 1 " + inventory)
        goal = "⊢ Expired m out 1 (ScalarMember.owns t)"
    flat = " ".join(log.split())
    if (log.count("error:") != 1 or "warning:" in log or log.count("⊢") != 1
            or not log.partition("\n")[0].endswith(diagnostic)
            or "target : Disposable m true Ty.int n (some j)" not in flat
            or context not in flat or not flat.endswith(goal)):
        raise ValueError(f"unexpected {module} rejection")


LINK = """import Body
import Program
namespace Campaign
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Views

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

""" + RULE.split(":= by")[0].replace("retire {p : Program}", "applied").replace(
    "    (link : Header.Linked library p)\n", "").replace("Rule γ p", "Rule γ program") + """:=
  retire linked live target room covers
end Campaign
"""


def witness(answer):
    return f"""import Program
import Theseus.Library.Execution
open Theseus
namespace Campaign
theorem witness : OutcomeOf Views.program (.normal {answer}) :=
  Theseus.Library.Execution.witness 2000 (by decide +kernel)
end Campaign
"""


def audit():
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    return """import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic Theseus.Framework
""" + traversal + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let banned := [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Steps,`Theseus.OutcomeOf,
    `Theseus.Reaches,`Theseus.RollbackTrace.record,`Theseus.AllocationTrace.record,`Theseus.CoreLife.ground,
    `Theseus.CoreLife.Accepted,`Theseus.CoreLife.Examples,`Theseus.Lifetime,`Theseus.TraceCheck,
    `Theseus.RollbackCheck,`Theseus.coalesce,`Theseus.Coalesce,`Theseus.StateMatch,
    `Theseus.RollbackTrace.Walk,`Theseus.Ledger.Walk,
    `Theseus.Trial,`Theseus.Applications,`Theseus.Fixture,`Theseus.Examples,`Theseus.Logic.adequacy,
    `Theseus.Logic.VerifiedMain,`Campaign.witness]
  importBarrier [`Body] [`Program,`Link,`Witness,`Theseus.Applications,`Theseus.Trial,
    `Theseus.Logic.Witnesses,`Theseus.Library.Dynamic.Client]
  importBarrier [`Witness] [`Body,`Link,`Library]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Library,`Body,`Program,`Link].contains mod then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name)) banned []
  audit "dispose" [``Campaign.dispose] banned
    [``Views.library,``Header.Linked.function,``ScalarMember.finalizer,``MethodBody.delete,
     ``Disposable.eval,``ScalarMember.Live.discharge]
  audit "retire" [``Campaign.retire] banned [``Campaign.dispose,``Expired.revoke,``Indexed.heap.exchange]
  audit "missing owner" [``Campaign.missingOwner] banned
    [``Indexed.Covers,``Indexed.Valid.allocation,``Logic.ownerKey]
  audit "omitted release" [``Campaign.omittedRelease] banned
    [``Campaign.dispose,``Expired.expired,``Expired.other,``ScalarMember.Live.excludes,``Disposable.eval]
  audit "application" [``Campaign.applied] banned
    [``Campaign.retire,``Campaign.linked,``Views.program,``Views.library]
  audit "witness" [``Campaign.witness] [``Campaign.retire,``Campaign.dispose,``Segment,``wp]
    [``Views.program,``initial_sound,``Theseus.run]
namespace Campaign
#print axioms dispose
#print axioms disjoint
#print axioms missingOwner
#print axioms omittedRelease
#print axioms retire
#print axioms linked
#print axioms applied
#print axioms witness
end Campaign
"""


def exercise(folder, origin, point, c):
    folder.mkdir()
    spec, (header, source) = model(c), render(c)
    record = dict(stage="source", point=point, case=asdict(c), origin=origin, variant="array",
                  header_sha256=digest(header), caller_sha256=digest(source), spec=spec,
                  automatic=False, assisted=True)
    try:
        (folder / "adjust.hpp").write_text(header)
        (folder / "case.cpp").write_text(source)
        write(folder / "result.json", record)
        translate(folder, record, None, declarations=True)
        record["stage"] = "observations"
        execute(folder, spec["allowed"], record, link=("--link", "adjust.hpp"), merge_equal=True)
        lean(folder, record, "Library")
        lean(folder, record, "Body", BODY + EXCLUSION + RULE)
        wrong = lean(folder, record, "Wrong", WRONG, status=1)
        line, col = next((i, line.index("delete[]") + 1)
                         for i, line in enumerate(header.splitlines(), 1) if "delete[]" in line)
        site = f"adjust.hpp:{line}:{col}"
        record["control_site"] = site
        if wrong.count("error:") != 2 or not all(part in wrong for part in (
                "error: Tactic `assumption` failed", "error: unsolved goals", site,
                "active : Disposable (Library.OneField.ending m (samples id root member)) false",
                "⊢ Disposable (Library.OneField.ending m (samples id root member)) true")):
            raise ValueError("wrong policy control failed unexpectedly")
        record["ownership_controls"] = []
        for mod, code in OWNERSHIP_CONTROLS.items():
            check_control(mod, lean(folder, record, mod, code, status=1))
            record["ownership_controls"].append(mod)
        lean(folder, record, "Program")
        lean(folder, record, "Link", LINK)
        lean(folder, record, "Witness", witness(spec["allowed"][0]))
        report = audit()
        output = lean(folder, record, "Audit", report)
        record["axiom_reports"] = check_axioms(report, output, "Campaign")
        modules = ("Library", "Body", "Program", "Link", "Witness", "Audit")
        replay = run(folder, record, "kernel", "lake", "env", "leanchecker", "-v", *modules,
                     env=dict(os.environ, LEAN_PATH=str(folder)))
        if sorted(replay.splitlines()) != sorted("replaying " + mod for mod in modules):
            raise ValueError("incomplete kernel replay")
        record["stage"] = "complete"
    finally:
        write(folder / "result.json", record)


def generator_checks():
    env = dict(os.environ, EPHYRA_TESTS="128", EPHYRA_SEED="84025201")
    env.pop("EPHYRA_REPLAY", None)
    checked(BINARY, "check", "dynamic", env=env)
    samples = stream("draw", "dynamic", env=env)
    for c in samples:
        model(c)
    if (len(samples) != 128 or {c.k for c in samples} != set(range(6))
            or {c.shape for c in samples} != set(range(12))
            or len({render(c)[0] for c in samples}) != 6
            or len({render(c)[1] for c in samples}) < 96):
        raise ValueError("incomplete dynamic coverage")
    for size in range(6):
        i = next(i for i, c in enumerate(samples) if c.k == size)
        original = samples[i]
        replay = dict(env, EPHYRA_REPLAY=f"84025201:{i}", EPHYRA_TESTS="0")
        if stream("draw", "dynamic", env=replay) != [original]:
            raise ValueError("non-identical replay")
        # Minimize a synthetic observation which distinguishes the empty,
        # singleton and larger cases, preserving header and return location.
        c = original
        while choices := c.candidates():
            for d in choices:
                model(d)
                if (c.shape != d.shape or min(2, c.k) != min(2, d.k)
                        or c.n+c.k <= d.n+d.k):
                    raise ValueError("invalid shrink")
            c = choices[0]
        if c.n or c.k != min(2, original.k):
            raise ValueError("missing edge shrink")
    print("Disposal generator, eligibility, replay and shrink checks passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    work = Path(mkdtemp(prefix="theseus-disposal-")).resolve()
    print(work, flush=True)
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    if args.check:
        generator_checks()
        return
    setup(work)
    cases = draws("dynamic")
    if args.boundaries:
        for i, sample in enumerate([(1, 0, 0), (2, 240, 1), (11, 240, 5)]):
            cases.append(("boundary", f"edge-{i}", Case("dynamic", *sample)))
    if not cases:
        parser.error("select a replay, a positive draw count or boundaries")
    summary = dict(planned=[[kind, point, asdict(c)] for kind, point, c in cases],
                   script_sha256=digest(Path(__file__).read_text()),
                   passed=0, failed=[])
    write(work / "summary.json", summary)
    for i, (kind, point, c) in enumerate(cases):
        try:
            exercise(work / f"{i:03d}-array", kind, point, c)
            summary["passed"] += 1
            print(kind, point, c, "passed", flush=True)
        except Exception as error:
            summary["failed"].append([i, point, str(error)])
            print(kind, point, c, error, flush=True)
        finally:
            write(work / "summary.json", summary)
    if summary["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
