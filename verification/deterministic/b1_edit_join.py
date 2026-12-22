"""Post-measurement audit for exactly one public edit row, trial and pass.

The caller supplies reviewed role records and live outputs of the baseline
reader. No JSON interface to unauthenticated observations is provided.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
try:
    import b1_edit_baseline as base
    from b1_edit_baseline import ROOT, TEST, LIB, arm, bound, t, need, same, key, load, tree, digest
finally:
    sys.path.pop(0)

SELF = "verification/deterministic/b1_edit_join.py"
JUDGMENTS = "verification/deterministic/stress/Judgments.lean"
SCHEMA = "theseus.b1-edit-join/1"
HELPERS = ["tests.framework.KernelDeps","tests.framework.AuditModules",
           "tests.framework.AuditParts","MaintenanceClient"]
CONTROLS = ["RankControls", "ReceiptCoverage", "Sibling", "SiblingCount", "SiblingReset", "SiblingAudit"]


def sources():
    files = {SELF, JUDGMENTS}
    for folder, mods in [
        ("", "KernelDeps AuditModules AuditParts Binding TransportWitness"),
        ("maintenance", "MaintenanceClient"), ("receipts", "ReceiptControls"),
        ("edits", "Rejection ReuseChecks BindingAudit Sibling SiblingCount SiblingReset SiblingAudit"),
        ("observation", "GetterAudit"), ("proofdata", "Retained"), ("ranked", "RankAudit RankControls")]:
        files.update(str(TEST / folder / (mod + ".lean")) for mod in mods.split())
    files.add(str(TEST / "ranked/RankUse.lean.in"))
    return sorted(files | set(base.sources()))


def role(r):
    return arm.request(*(r[k] for k in ("row", "case", "trial", "output", "arm")))


def identity(roles):
    """The unit of comparison has both edits and all and only this cohort's arms."""
    row, i, out = (roles[0][k] for k in ("row","trial","output"))
    arms = arm.ARMS[row]
    order = arms if i % 2 else arms[::-1]
    requests = [arm.request(row,case,i,out,a) for case in arm.CASES for a in order]
    for r, expected in zip(roles,requests,strict=True):
        same({k:r[k] for k in expected},expected,"different edit pair")
        same(r["review"],roles[0]["review"],"mixed reviews")
    waves = [r["wave"] for r in roles]
    need(all(type(w) is int and w > 0 for w in waves) and waves == sorted(set(waves)),
         "reordered waves")
    return dict(row=row,trial=i,output=out)


def bind(run, joins, src, roles):
    """Separate reviewed supervisor descriptor, never a second B1 reservation."""
    group = identity(roles)
    for folder in (run, joins):
        need(folder.is_absolute() and folder.resolve(strict=True)==folder and folder.is_dir()
             and not folder.is_relative_to(ROOT) and not re.search(r"[:\\\s]",str(folder)),
             "external directory")
    need(not joins.is_relative_to(run) and not run.is_relative_to(joins), "overlapping outputs")
    files = {name:digest(ROOT/name) for name in sources()}
    same(files, {name:src["files"][name]["sha256"] for name in files}, "source drift")
    return dict(schema=SCHEMA, group=group, roles=[key(r) for r in roles],
                revision=src["commit"], files=files, run=str(run),
                folder=str(joins/("join-"+key(group))),env=arm.environment())


def material(run, roles, observations):
    """Reauthenticate actual arm packages. Do not import, follow or stage their other parent."""
    group = identity(roles)
    pairs, evidence, owners = {}, [], {}
    inputs = edit_inputs = None
    end = 0
    for r, obs in zip(roles,observations,strict=True):
        same(obs["role"], key(r), "unverified arm role")
        if r["key"]==r["owner"]:
            need(obs["baseline"] not in owners.values(),"shared baseline")
            owners[r["owner"]] = obs["baseline"]
        same(obs["baseline"],owners[r["owner"]],"different ancestor")
        need(end <= obs["clock"]["startNs"] < obs["clock"]["endNs"], "nonserial arms")
        end = obs["clock"]["endNs"]
        folder, seed, old = arm.paths(run,r)
        rec = base.receipt(run,role(r))
        same([rec["baseline"],rec["records"]["arm"],sha256(t.encode(rec)).hexdigest()],
             [obs["baseline"],obs["report"],obs["supervisor"]],"crossed slot receipt")
        pkg = folder / "package"
        hashes = tree(pkg)
        same(key(hashes),obs["after"],"package changed")
        pins = load(seed / "prepare/support.json")
        expected = {rel:row["sha256"] for rel,row in pins.items()}
        same(key(expected),obs["support"],"closure substituted")
        # Only the released dependency names can occupy the common import root.
        same(sorted(n for n in expected if "/" not in n and n.endswith(".olean") and n!="Qq.olean"),
             sorted(m+".olean" for m in ((bound.ranked.COMMON-{"Qq","EditInputs"}) | arm.EXTRAS)),
             "unexpected root module")
        same({n:hashes[str(LIB/n)] for n in expected},expected,"dependency drift")
        stamp = {n:hashes[n] for n in ("EditInputs.lean",str(LIB/"EditInputs.olean"))}
        if inputs is None:
            inputs, edit_inputs = expected, stamp
        same([expected,stamp],[inputs,edit_inputs],"different support or EditInputs")
        task, source, payload = arm.edit(r,old)
        mod = r["module"]
        leaf = str(LIB/(mod+".olean"))
        same([hashes[mod+".lean"],(pkg/(mod+".lean")).read_bytes()==source],
             [obs["source"],True],"edited source mismatch")
        need(task.name==arm.CASES[r["case"]] and mod=="Measured"+task.name, "opposite case")
        need(all(hashes[n]==sha256(data).hexdigest() for n,data in payload.items()), "sidecar drift")
        pairs.setdefault(r["arm"],[]).append((task,pkg,hashes[leaf]))
        evidence.append(dict(slot=r["key"],receipt=obs["supervisor"],package=obs["after"],
                             source=obs["source"],object=hashes[leaf],module=mod,roots=task.roots()))
    for name in arm.ARMS[group["row"]]:
        first, second = pairs[name]
        need(first[2] != second[2], "same object for distinct parents")
    return dict(group=group,arms=evidence,support=key(inputs),editInputs=edit_inputs,endNs=end),pairs,inputs


def segment(src, start, stop):
    need(src.count(start)==src.count(stop)==1 and src.index(start)<src.index(stop), "public cut drift")
    return src[src.index(start):src.index(stop)]


def public(path):
    return (ROOT / TEST / path).read_bytes().decode()


def inputs_source():
    """Keep the existing examples' actual premises. Exclude both earlier complete callers."""
    checks = public("edits/ReuseChecks.lean")
    return ("import ReuseCount\nimport ReuseReset\nimport Rejection\nimport Theseus.Logic.CheckedBatch\n"
            "namespace BindingTest\nopen Theseus Theseus.Logic Theseus.Library OwnerDestroy\n" +
            segment(public("Binding.lean"),"def exampleSite :","/-- The nonempty owner") +
            "end BindingTest\nnamespace TransportWitness\nopen Theseus\n" +
            segment(public("TransportWitness.lean"),"def payload :","def data (n :") +
            "end TransportWitness\n" +
            segment(checks,"noncomputable section","theorem run (") +
            segment(checks,"theorem newWinner (","#print axioms run") +
            segment(checks,"#print axioms newWinner","theorem both :") +
            segment(checks,"theorem deletedBody (","#print axioms issued") +
            "#print axioms issued\n#print axioms deletedBody\nend OwnerReset.Replay\nend\n")


LIVE = """import MeasuredCount
import MeasuredReset
import JoinInputs
import tests.framework.KernelDeps

noncomputable section
open Theseus Theseus.Framework Theseus.Logic Theseus.Library
namespace Count.Replay
open Witness

theorem runEdited (x y : Int) :
    Iteration (exampleArgs x y) Pair.editA edited :=
  (exchanged (exampleArgs x y) ⟨cursor x y,input x y,counter x y,initial,Nat.zero_lt_one⟩).2.1
#print axioms runEdited
end Count.Replay

namespace OwnerReset.Replay

theorem bothEdited :
    Transfer actual Pair.editB none 7 (word store) ∧
    Transfer actual Pair.editB incoming 3 [] ∧ ¬Unique.Apart old old := by
  have target : Unique.Target store (some 4) :=
    ⟨TransportWitness.payload,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have after := (exchanged actual support).2.1
  exact ⟨after.1,after.2 4 17 target rfl,fun h => h 1 rfl rfl⟩
#print axioms bothEdited
end OwnerReset.Replay
end

open Lean Theseus.Tests
set_option maxHeartbeats 14000000 in
run_meta do
  let env ← getEnv
  let blocked := [``Count.Replay.parent,``OwnerReset.Replay.parent,`ReuseChecks,`Sibling,
    `ReceiptCount,`ReceiptReset,`Observers,`Pair.Rejection]
  checkPass env [``Count.Replay.runEdited] (``OwnerReset.Replay.exchanged :: ``Pair.editB :: blocked)
    [``Count.Replay.exchanged,``Count.Witness.cursor,``Count.Witness.input,
     ``Count.Witness.counter,``Count.Counter.assign,``Pair.editA]
  checkPass env [``OwnerReset.Replay.bothEdited] (``Count.Replay.exchanged :: ``Pair.editA :: blocked)
    [``OwnerReset.Replay.exchanged,``OwnerReset.Replay.support,``OwnerReset.Replace.assign,``Pair.editB]
  checkPass env [``OwnerReset.Replay.issued] [``Count.Replay.exchanged,``OwnerReset.Replay.exchanged]
    [``OwnerReset.Replay.store]
"""


COVERAGE = ("missing", "unknown", "trailing", "swapped")


def coverage_source():
    """Use the public tape refutations without importing either assembled receipt parent."""
    block = segment(public("receipts/ReceiptControls.lean"), "theorem missing (", "theorem staleBindings (")
    same(re.findall(r"^theorem (\w+) ", block, re.M), list(COVERAGE), "receipt cut")
    return ("import RankCount\nimport RankReset\nimport ReceiptProfiles\nimport tests.framework.KernelDeps\n"
            "namespace ReceiptCases\nopen Theseus.Framework.Revalidate\n" + block
            + "".join("#print axioms " + name + "\n" for name in COVERAGE) + """
set_option maxHeartbeats 4000000 in
run_meta do
  let env ← Lean.getEnv
  let ban := [``Count.Replay.parent,``OwnerReset.Replay.parent,`Count.Replay.exchanged,
    `OwnerReset.Replay.exchanged]
  for (roots, prior) in [([``missing,``swapped],``Count.Replay.prior),
                         ([``unknown,``trailing],``OwnerReset.Replay.prior)] do
    for root in roots do
      Theseus.Tests.checkPass env [root] ban [prior,``Plan.Loaded.reject]
end ReceiptCases
""")


def control_source(mod):
    if mod == "ReceiptCoverage":
        return coverage_source()
    path = ("ranked/" if mod == "RankControls" else "edits/") + mod + ".lean"
    text = public(path)
    if mod in {"SiblingCount","SiblingReset"}:
        # Only the import changes. The live candidate now refers to the original rank certificate.
        case = mod.removeprefix("Sibling")
        text = bound.once(text,"import Reuse"+case+"\n","import Rank"+case+"\n")
    if mod=="SiblingAudit":
        text = bound.once(text,"import ReuseChecks\n","import JoinInputs\n")
        for missing in ("Count.Replay.run","OwnerReset.Replay.both"):
            text = bound.once(text,"``"+missing+",","`"+missing+",")
    return text


def assumptions(row, name):
    prefix = "'"+name+"' "
    need(row.startswith(prefix),"different declaration " + name)
    report = row[len(prefix):]
    if report=="does not depend on any axioms":
        return
    m = re.fullmatch(r"depends on axioms: \[([^\]]+)\]",report)
    need(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},
         "unexpected assumption for " + name)


def diagnostics(mod, log):
    lines = log.splitlines()
    if mod in {"CheckCount","CheckReset","GetterLinks","GetterAudit","RankAudit"}:
        return bound.reader.audit(mod,log)
    if mod in HEADLESS:
        same(log,"","unexpected output " + mod)
        return
    if mod in ("SiblingCount","SiblingReset"):
        case = mod.removeprefix("Sibling")
        same(lines.pop(0),case.lower()+".dag.json accepted trial a, deferred unresolved, sibling fixed b, "
             "rejected a, reopened b, unrelated goal preserved","sibling state")
    if mod=="SiblingAudit":
        same(lines[2:],[f"Sibling.{c}Edit.parent contains {c.lower()}.dag.json applied to the second binder"
                        for c in ["Count","Reset"]],"embedded final binders")
        lines=lines[:2]
    for line, expected in zip(lines,REPORTS[mod],strict=True):
        assumptions(line,expected)


HEADLESS = {*HELPERS, "Sibling"}
REPORTS = {
    "JoinLive":["Count.Replay.runEdited","OwnerReset.Replay.bothEdited"],
    "JoinInputs":["Count.Replay.newWinner","OwnerReset.Replay.issued","OwnerReset.Replay.deletedBody"],
    "Rejection":["Pair.Rejection."+s for s in ("prior accepted keyRead policyChanges conservative "
                 "substitutions negativeLookup ambiguous cleanupMatches destructorChange contextChanges siblings").split()],
    "RankControls":[ns+"."+f for ns,negative in [("Count.Replay","newPriority"),("OwnerReset.Replay","lostLifetime")]
                    for f in ["fromTrace","stableChoice",negative]],
    "ReceiptCoverage":["ReceiptCases."+n for n in COVERAGE],
    "SiblingCount":["Sibling.CountEdit.parent"],
    "SiblingReset":["Sibling.ResetEdit.parent"],
    "SiblingAudit":["Sibling.CountEdit.changedKey","Sibling.ResetEdit.changedTarget"],
}


def copy(s, path, origin, pin):
    same(digest(origin),pin,"copy source " + origin.name)
    same(s.file(path,origin.read_bytes()),pin,"copy target " + origin.name)


def compile_one(s, folder, support, tag, mod, code):
    name = mod.replace(".","/")
    src, obj = folder/(name+".lean"), folder/(name+".olean")
    s.file(src,code)
    search = str(folder) if folder==support else os.pathsep.join(map(str,[folder,support]))
    log = s.job(tag+"-"+mod.replace(".","-"), "audit", folder,
                [*base.FLAGS,"-R",".","-o",obj,src], LEAN_PATH=search)
    s.file(obj)
    for suffix in base.SUFFIXES[1:]:
        side = folder/(name+suffix)
        if side.exists():
            s.file(side)
    diagnostics(mod,log)


def replay(s,folder,support,tag,modules):
    search = str(folder) if folder==support else os.pathsep.join(map(str,[folder,support]))
    lines = s.job(tag+"-replay","replay",folder,["leanchecker","-v",*modules], LEAN_PATH=search)
    same(sorted(lines.splitlines()),sorted("replaying "+m for m in modules),"partial replay "+tag)


def prepare(s,support,first,inputs,stamp):
    for rel,pin in inputs.items():
        copy(s,support/rel,first/LIB/rel,pin)
    edit = "EditInputs.olean"
    copy(s,support/edit,first/LIB/edit,stamp[str(LIB/edit)])
    for mod in HELPERS:
        src = ("maintenance/MaintenanceClient" if mod=="MaintenanceClient" else mod.split(".")[-1])+".lean"
        compile_one(s,support,support,"public",mod,public(src))
    for mod,code in [("Rejection",public("edits/Rejection.lean")),("JoinInputs",inputs_source())]:
        compile_one(s,support,support,"public",mod,code)
    replay(s,support,support,"public",[*HELPERS,"Rejection","JoinInputs"])


def stage(s,support,kind,tasks):
    """Each root object and payload must come from its own edited arm."""
    target=s.out/"proofs"/kind
    mode=arm.MODE[kind]
    names=[]
    same([case.name for case,_,_ in tasks],list(arm.CASES.values()),"both case slots required")
    for case,pkg,pin in tasks:
        mod="Measured"+case.name
        leaf=mod+".olean"
        copy(s,target/leaf,pkg/LIB/leaf,pin)
        names.append(mod)
        if mode!="direct":
            leaf="getter"+case.side+".dag.json"
            copy(s,target/leaf,pkg/leaf,bound.w.prior.PROOFS[leaf])
        if mode=="subproof":
            leaf=case.name.lower()+".dag.json"
            copy(s,target/leaf,pkg/LIB/leaf,bound.w.prior.PROOFS[leaf])
            same(digest(pkg/leaf),digest(target/leaf),"installed proposal mismatch")
            tape=case.name.lower()+".json"
            copy(s,target/tape,pkg/tape,digest(t.src.SRC/tape))
    files=bound.audits(target,mode)
    expected=["CheckCount","CheckReset","GetterLinks" if mode=="direct" else "GetterAudit"]
    if mode=="subproof":
        expected.append("RankAudit")
    payloads=[] if mode=="direct" else ["getterA.dag.json","getterB.dag.json"]
    same(sorted(files),sorted([m+".lean" for m in expected]+payloads),"audit coverage")
    for leaf in payloads:
        same((target/leaf).read_bytes()==files[leaf],True,"audit payload drift")
    for mod in expected:
        compile_one(s,target,support,kind,mod,files[mod+".lean"])
    compile_one(s,target,support,kind,"JoinLive",LIVE)
    replay(s,target,support,kind,[*names,*expected,"JoinLive"])
    return target


def controls(s,support,retained):
    folder=s.out/"controls"
    for case in bound.CASES:
        for ext in [".dag.json",".json"]:
            name=case.name.lower()+ext
            pin=(bound.w.prior.PROOFS[name] if ext==".dag.json" else digest(t.src.SRC/name))
            copy(s,folder/name,retained/name,pin)
    for mod in CONTROLS:
        compile_one(s,folder,support,"controls",mod,control_source(mod))
    replay(s,folder,support,"controls",CONTROLS)


def compare(s,support,direct,other,arm_name):
    for case in bound.CASES:
        leaf="Measured"+case.name+".olean"
        names=case.roots()
        out=s.job(arm_name+"-goals-"+case.name,"judgment",support,
                  ["lean","-j1","--run",ROOT/JUDGMENTS,direct/leaf,other/leaf,*names],
                  LEAN_PATH=str(support))
        same(out.splitlines(),names,"changed public judgment")


def process(run,joins,src,roles,observations,policy_pin,*,writing=False):
    """An approved read-only view of finished groups drives a separate, charged audit job."""
    spec=bind(run,joins,src,roles)
    same(key(spec),policy_pin,"unreviewed comparison")
    folder=Path(spec["folder"])
    if writing:
        need(all(os.environ.get(k) == v for k, v in spec["env"].items()), "join environment")
    s=base.Session(folder,writing)
    report, clock=folder/"report.json", folder/"clock.json"
    clocks=dict(startNs=monotonic_ns()) if writing else load(clock)
    view,pairs,inputs=material(run,roles,observations)
    support=folder/"common"
    first=next(iter(pairs.values()))[0][1]
    prepare(s,support,first,inputs,view["editInputs"])
    targets={kind:stage(s,support,kind,tasks) for kind,tasks in pairs.items()}
    # The reference for the reuse-only experiment is declaration reuse within this trial.
    names=arm.ARMS[view["group"]["row"]]
    for name in names[1:]:
        compare(s,support,targets[names[0]],targets[name],name)
    controls(s,support,targets[names[-1]])
    same(material(run,roles,observations)[0],view,"inputs changed during audit")
    same(bind(run,joins,src,roles),spec,"source or route changed")
    t.jobcost.serial(s.records)
    if writing:
        clocks["endNs"]=monotonic_ns()
        t.write(clock,t.encode(clocks))
    need(clocks.keys()=={"startNs","endNs"} and all(type(n) is int for n in clocks.values()) and
         view["endNs"] <= clocks["startNs"] <= s.stages[0]["usage"]["startNs"] <
         s.stages[-1]["usage"]["endNs"] <= clocks["endNs"],"join chronology")
    s.file(clock)
    files=tree(folder)
    if not writing:
        files.pop("report.json")
    need(files.keys()==s.expected,"auxiliary inventory")
    result=dict(schema=SCHEMA,scope="post-measurement-only",acceptance=False,policy=policy_pin,
                **view,tree=key(files),clock=clocks,stages=s.stages)
    if writing:
        t.write(report,t.encode(result))
    else:
        same(load(report),result,"different join")
    return result


def verify(run,joins,src,roles,observations,policy_pin,report_pin):
    file=Path(bind(run,joins,src,roles)["folder"])/"report.json"
    same(digest(file),report_pin,"supervisor join pin")
    result=process(run,joins,src,roles,observations,policy_pin)
    same(digest(file),report_pin,"changed under review")
    return result


def groups(roles,observations):
    """Group only after the upstream 100-slot reducer has verified the full series."""
    grouped={}
    for r,o in zip(roles,observations,strict=True):
        name=(r["row"],r["trial"],r["output"])
        selected,records=grouped.setdefault(name,([],[]))
        selected.append(r)
        records.append(o)
    need(len(grouped)==len(arm.ARMS)*len(arm.TRIALS)*len(arm.PASSES),"missing group")
    for selected,records in grouped.values():
        identity(selected)
        yield selected,records


def account(roles,observations,verified):
    """Consume only live verify results in deterministic first-occurrence order."""
    before=base.reduce_series(roles,observations)
    out=[]
    end=observations[-1]["clock"]["endNs"]
    for (rs,obs),report in zip(groups(roles,observations),verified,strict=True):
        same(report["group"],identity(rs),"wrong trial")
        same(report["endNs"],obs[-1]["clock"]["endNs"],"different completion")
        same([item["receipt"] for item in report["arms"]],[o["supervisor"] for o in obs],
             "other observations")
        need(end <= report["clock"]["startNs"],"overlap with measured slots or earlier audit")
        end=report["clock"]["endNs"]
        out.append(report)
    return dict(measured=before,semantic=out,acceptance=False)
