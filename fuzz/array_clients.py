"""Assisted projections of the frozen dynamic and RefArray grammars."""
import shutil
import json

from proof_campaign import ROOT, HEADERS, check_axioms, execute, translate, screen
from proof_refarray import INCLUDE, NESTED
from source_views import lean, digest, write


def open_claim(case):
    spec = case.spec()
    answer, = spec["allowed"]
    if case.family == "dynamic":
        return f"""
open Library Dynamic.Client
def Domain (xs : List Int) (lo n i : Nat) : Prop :=
  0 < xs.length ∧ xs.length ≤ 2147483647 ∧ lo + n ≤ xs.length ∧ i < xs.length ∧
  ∀ x ∈ xs, Fits x

theorem admissible : Domain {spec["inputs"]} {spec["offset"]} {spec["count"]} {spec["index"]} :=
  by simp [Domain,Fits]

theorem caller (contract : Reverse.Spec program "_Z7reversePii") :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  apply Projected.useSlice (cpp_select% (Projected.arguments program)) contract
  · rfl
  · decide +kernel
  · exact admissible.2.2.2.2
  · exact admissible.2.1
  · rfl
"""
    obj = case.library().tracked
    typ = "Theseus.Library.Mini.Item" if obj else "Number"
    e = "(objectsOf (Objects.resource locs))" if obj else "integers"
    pre = "Objects.pre file locs" if obj else "Numbers.pre file"
    extra = " (objs : Header.Linked Theseus.Library.Mini.library program)" if obj else ""
    apply = ("Objects.verify entry admissible objs (by constructor <;> first | decide +kernel | "
             "unfold Fits; decide +kernel)" if obj else
             "Numbers.verify entry admissible (by unfold Fits; decide +kernel) "
             "(by unfold Fits; decide +kernel) (by decide +kernel)")
    return f"""
open Library.RefArray Library.RefArray.Caller
def args := cpp_select% (Projected.arguments program)
def file := args.file
def locs := args.locs
def selectedCase := args.selected
def interior := args.middle
theorem admissible : Request selectedCase.template file interior args.choice := by
  constructor <;> decide +kernel
theorem agrees : args.choice = {json.dumps(spec["choice"])} ∧
    selectedCase = Selection.{spec["selection"]} ∧ interior = {json.dumps(spec["middle"])} ∧
    file.tail.j = {spec["index"]} ∧ args.x = {spec["inputs"][0]} ∧ args.y = {spec["inputs"][1]} :=
  by decide +kernel
#print axioms agrees
theorem entry : Caller.Entry program selectedCase.template file {e} interior
    ({pre} args.x args.y) := by rfl
theorem caller {{V : View {typ}}}{extra}
    (spec : Spec program selectedCase.template V {e})
    (setup : Setup program selectedCase.template V {e}) :
    VerifiedMain program (· = {answer}) (fun _ => False) :=
  {apply} spec setup
"""


def provider(case):
    answer, = case.spec()["allowed"]
    if case.family == "dynamic":
        return f"""import Theseus.Library.Dynamic.Source
import Theseus.Applications.ReverseCompat
import Theseus.Logic.Normal
namespace Campaign
open Theseus Logic Library
theorem header : Header.Linked Dynamic.library program := by
  constructor <;> first | rfl | decide
theorem implementation : Reverse.Spec program Dynamic.source.fn :=
  Applications.Range.implementation (Dynamic.matching header) Dynamic.valid
theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller implementation
theorem safe : NormalResult program {answer} := verified.normal
"""
    # Preserve the exact launch recipe for supplying the public contract.
    link = case.library().proof().split("set_option maxRecDepth 32768")[0]
    return """import Theseus.Library.RefArray.Construction
import Theseus.Logic.Normal
namespace Campaign
open Theseus Theseus.Logic
""" + link


def witness(case):
    spec = case.spec()
    answer, = spec["allowed"]
    dynamic = case.family == "dynamic"
    fuel = 500 if dynamic else 2000
    disposal = ""
    if dynamic:
        n = len(spec["inputs"])
        disposal = f"""open AllocationTrace
theorem disposal : ∃ j, Projection program .all (initial program)
    [.acquire ⟨j,true,{n}⟩, .release ⟨j,true,{n}⟩, .boundary []] (.final (.normal {answer})) :=
  array_witness fixed (by decide +kernel)
#print axioms disposal
"""
    return f"""import Program
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness
namespace Campaign
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats {4000000 if dynamic else 8000000}
private theorem fixed : run program {fuel} (initial program) = some (.normal {answer}) :=
  Library.Execution.completed {fuel} (by decide +kernel)
theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed
#print axioms witness
{disposal}
end Campaign
"""


def check_claims(case):
    spec = case.spec()
    answer, = spec["allowed"]
    controls = case.library().controls()
    tests = "".join(controls.values())
    reports = "".join("#print axioms reject_" + name + "\n" for name in controls)
    if case.family == "dynamic":
        facts = """open Theseus.AllocationTrace
theorem inhabited : ∃ xs lo n i, Domain xs lo n i := ⟨_,_,_,_,admissible⟩
"""
        blocked = "`Theseus.Library.Dynamic.Link, `Theseus.Library.Dynamic.Source, `Theseus.Applications.ReverseCompat"
        use = "``Projected.useSlice, ``Framework.Sites.collect, ``Library.Dynamic.Client.verify"
        body = "``Applications.Range.implementation"
        forbidden = "`Theseus.Library.Reverse.implementation, `Theseus.Library.Dynamic.reverse_spec"
    else:
        facts = f"""open Library.RefArray Library.RefArray.Caller
theorem inhabited : ∃ d g m c, Request d g m c := ⟨_,_,_,_,admissible⟩
theorem cost : file.tail.cost = {spec["private_slots"]} := rfl
def states := (List.range (file.tail.calls.length+1)).map fun n =>
  Caller.swapped (file.tail.calls.take n) false interior true
theorem prefixes : states = {json.dumps(spec["states"])} := rfl
#print axioms cost
#print axioms prefixes
"""
        blocked = "`Theseus.Library.RefArray.Construction, `Theseus.Library.RefArray.Implementation"
        use = "``Library.RefArray.Caller.verify, ``entry"
        body = "``Library.RefArray.setup_link"
        forbidden = "`Theseus.Library.RefArray.Results"
    src = (ROOT / "tests/LogicDependencies.lean").read_text()
    deps = src[src.index("private def dependencies"):src.index("/-- A public tactic")]
    return f"""import Link
import Witness
import Lean
namespace Campaign
open Lean Theseus Theseus.Logic Theseus.Library
set_option maxRecDepth 32768
set_option maxHeartbeats 25000000
{facts}
{tests}
theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩
#print axioms inhabited
#print axioms exactResult
{reports}
{deps}
run_cmd Lean.Elab.Command.liftCoreM do
  let headerEnv := (← getEnv).header
  importBarrier [`Caller,`Arguments] [{blocked},`Link,`Witness]
  importBarrier [`Witness] [`Caller,`Link,`Arguments]
  let bounded := [``Theseus.run,``Theseus.explore,``OutcomeOf,``adequacy,``witness]
  for name in headerEnv.moduleNames, data in headerEnv.moduleData do
    if [`Caller,`Arguments].contains name then
      audit s!"open helpers {{name}}" (data.constants.toList.map (·.name))
        (bounded ++ [``implementation,``header,``verified]) []
  audit "open" [``caller] bounded [``program,``Projected.arguments,{use}]
  audit "linked" [``verified] (bounded ++ [{forbidden}])
    [``caller,``implementation,``header,``Header.Linked,{body}]
  audit "safe" [``safe] [``Theseus.run,``witness] [``verified,``adequacy]
  audit "witness" [``witness] [``VerifiedMain,``caller,``verified] [``initial_sound]
end Campaign
"""


def modules(case):
    code = """import Program
import Arguments
namespace Campaign
open Theseus Theseus.Logic
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000
""" + open_claim(case) + """
#print axioms admissible
#print axioms caller
end Campaign
"""
    screen(code)
    return dict(Caller=code, Link="import Caller\n" + provider(case) + """
#print axioms header
#print axioms implementation
#print axioms verified
#print axioms safe
end Campaign
""", Witness=witness(case), Audit=check_claims(case))


def exercise(folder, case, controls):
    folder.mkdir()
    source, spec = case.render("source"), case.spec()
    dynamic = case.family == "dynamic"
    record = dict(stage="start", case=dict(family=case.family, n=case.n, k=case.k, shape=case.shape),
                  spec=spec, automatic_client=False, source=digest(source), controls=[])
    try:
        (folder / "case.cpp").write_text(source)
        header = HEADERS[case.family]
        (folder / header).parent.mkdir(parents=True)
        shutil.copy2(ROOT / header, folder / header)
        nested = []
        link = ["--link", header]
        if not dynamic:
            for name in NESTED:
                shutil.copy2(ROOT / name, folder / name)
                nested.append(folder / name)
            link += ["--include", INCLUDE]
        record["stage"] = "translation"
        record["program"] = digest(translate(folder, controls, link, nested))
        record["stage"] = "execution"
        execute(folder, spec["allowed"], record, nodes=10_000_000 if dynamic else 500_000, link=link)
        lean(folder, record, "Program")
        args = "DynamicArguments" if dynamic else "BorrowArguments"
        lean(folder, record, "Arguments", (ROOT / f"fuzz/{args}.lean").read_text())
        for mod, text in modules(case).items():
            log = lean(folder, record, mod, text)
            record.setdefault("audits", {})[mod] = check_axioms(text, log, "Campaign")
        record.update(stage="pass", controls=list(case.library().controls()))
        return record
    finally:
        write(folder / "result.json", record)
