"""Arm-specific source controller for the ordered public invalidation comparison.

No process launch or execution receipt. Build from a freshly derived b1_changes.plan.
The plan inputs are trusted, while any recorded observations require independent review.
"""
from pathlib import PurePosixPath
from copy import deepcopy
from hashlib import sha256
import json
import re

import b1_changes as changes

# The reviewed ordered maintenance row and original six UTF-8 texts.
POLICY = "a562ff06e85c9029188790c048b934a4ad3d1bcfafe099a2d281a97ffb4f1f74"
HEADERS = "69f3593cff7f7a3386a765bc1345675b54159ad3ff500b0c326c3b0bfb7ef602"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(v):
    return json.dumps(v,sort_keys=True,separators=(",",":"),ensure_ascii=True,allow_nan=False)


def same(left,right,what):
    need(canonical(left)==canonical(right),"changed "+what)


def pin(v):
    return sha256(canonical(v).encode()).hexdigest()


ROOT = "examples/deterministic/"
ARMS = ("fresh","span","declaration","effect")
CHANGES = ("transitive-include","valid-substitute","broken-substitute")
POLICIES = ("different-import","different-instance","different-attribute")
CHECKS = ("stale-import","newly-preferred-rule","toolchain-identity",
          "same-type-changed-body","missing-negative-lookup")
STAGES = ("setup","discovery","native","selection","receipts","policy","dependencies","negative-lookups","validation","search",
          "elaboration","checking","audit","replay","controls")
UNRESOLVED = (
    "ordinary parent body, changed local proof and caller coverage",
    "authenticated same-arm seed or immediate predecessor receipts and operative registry",
    "installer and supervisor attestation of sources, closure, options and toolchain",
    "instrumented first attempt, failures, controls, replay and fresh cross-check",
)


def span(texts, file, start, end=None):
    """Exact byte interval. Preserve the LF, preceding byte offset and original path."""
    file=ROOT+file
    lines=texts[file].splitlines(keepends=True)
    first,=[i for i,x in enumerate(lines) if x.startswith(start)]
    last=first if end is None else next(i for i in range(first+1,len(lines)) if lines[i].rstrip("\n")==end)
    data="".join(lines[first:last+1])
    return dict(file=file,first=first+1,last=last+1,byte=len("".join(lines[:first]).encode()),text=data)


def spans(case):
    f=case["files"]
    if case["case"]=="edit-a":
        return dict(getter=span(f,"a/accumulator.hpp","  int get("),
                    parent=span(f,"count.hpp","template<class Iterator, class T>","}"),
                    dependency=span(f,"count.hpp","  bool operator!="))
    return dict(getter=span(f,"b/owner.hpp","  int* get("),
                parent=span(f,"b/owner.hpp","  void reset(","  }"),
                dependency=span(f,"b/owner.hpp","  ~OwnerCell("))


def policy(item):
    x=item["policy"]
    same(sorted(x),sorted(POLICIES),"policy fields")
    need(all(type(v) is bool for v in x.values()),"non-Boolean policy")
    return ([["selectedRead",20000]] if x["different-attribute"] else []) + (
            [["localRead",10000]] if x["different-instance"] else []) + (
            [["importedRead",900]] if x["different-import"] else []) + [["fallback",100]]


def decision(before,now):
    """Derive expected cuts from the immediate edit, separately from any prover output."""
    edit=now["edits"][-1]
    side=now["case"][-1].upper()
    x,y=spans(before),spans(now)
    movement={k:x[k]!=y[k] for k in x}
    # An expected exact function comparison, discharged in InvArm for the declaration arm.
    change = edit in CHANGES or edit=="change-layout"
    policy_change=policy(before)!=policy(now)
    life_change=edit=="change-destructor-or-exception"
    reason=("getter" if change else "policy" if policy_change else "lifetime" if life_change else None)
    same(change,(before["getter"],before["wide"])!=(now["getter"],now["wide"]),"getter transition")
    same(policy_change,edit in POLICIES,"candidate transition")
    same(edit=="flags",before["translations"][0]["roots"]!=now["translations"][0]["roots"],"include flags")
    # Source movement in the constructor alone can displace a later observer,
    # even though its path and column inside the declaration are identical.
    # Never infer a native equality or validity merely from these byte intervals.
    parent = ("A raw signed-pointer hit and miss plus Position<int> guard and count" if side=="A"
              else "B reset null and replacement, retirement order, slots and target disposal")
    return dict(spanChanged=movement,spanBefore=x,spanAfter=y,expectDeclarationChange=change,
                expectFailedGuard=reason,priorTable=policy(before),currentTable=policy(now),
                parent=parent,dependency=("operator!=" if side=="A" else "destructor"),
                changedFiles=sorted(f for f in before["files"] if before["files"][f]!=now["files"][f]),
                changedRoots=edit=="flags")


def strategy(arm,cut,previous,current):
    """A proposal filter may miss. Every proposed theorem still needs the same semantic gate."""
    need(arm in ARMS,"unknown arm")
    if arm=="fresh":
        return "reconstruct",["current"]
    if arm=="span" and cut["spanChanged"]["getter"]:
        return "span-miss",["span"]
    if arm=="declaration" and cut["expectDeclarationChange"]:
        return "declaration-miss",["declaration"]
    stages=([arm] if arm!="effect" else [])+["guard"]
    if cut["expectFailedGuard"]:
        return "stale-"+cut["expectFailedGuard"],stages
    if any(p["wide"] or p["getter"]!="original" or any(p["policy"].values())
           for p in [previous,current]):
        return "no-checked-prior",stages
    return "typed-candidate",stages+["use"]


def target(case):
    side=case["case"][-1].upper()
    if case["getter"] in ("transitive-include","broken-substitute"):
        return dict(result=("4" if case["getter"]=="transitive-include" else "0") if side=="A" else "null",
                    expected="3" if side=="A" else "target(7)", outcome="counterexample",
                    unit="Version.Ordered.At"+side+".changedClient",
                    witness="Version.Ordered.At"+side+".disagreement",
                    orders=["Version.Ordered.At"+o+".changedClient" for o in ("AB","BA")])
    return dict(result="n" if side=="A" else "ptr(targetOf holding)",outcome="preserved",
                unit="Version.Ordered.AtB.link" if case["wide"] else "Version.link",witness=None,
                orders=["Version.Ordered.At"+o+".link" for o in ("AB","BA")])


def table(row):
    return "⟨["+",".join(f"candidate original `Version.{n} {q}" for n,q in row)+"],[],4⟩"


def adjacent(side,cut,stages):
    """No text, command or proof is imported from a previous arm.
    The predecessor header is reimported under a fresh namespace by the supervisor.
    """
    a=side=="A"
    owner,member,sig=("Accumulator","value","int () const noexcept") if a else ("OwnerCell","ptr","int *() const noexcept")
    text=f'''
def previous := cpp_select% (select Pair.previous_declarations (.method "{owner}" "get") (some "{sig}"))
def oldField := cpp_select% (field Pair.previous_declarations "{owner}" "{member}")
def original := {"alpha" if a else "beta"}
def past := GetterPlan.env Pair.previous oldField.field {table(cut["priorTable"])}
def present := GetterPlan.env Pair.inv{side} part.field {table(cut["currentTable"])}
def saved : Plan.Receipt Param (trace original) :=
  ⟨past.args,past.substitution,(trace original).capture past,(trace original).resolve past⟩

theorem keys : previous.key = getter.key ∧ getter.key = original.data.call.key := ⟨rfl,rfl⟩

theorem absence :
    (Binding.read present.program original.absent).functions = [] ∧
    (Binding.read present.program original.absent).constant = false ∧
    (Binding.read past.program original.absent).functions = [] ∧
    (Binding.read past.program original.absent).constant = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem winners :
    past.policy.choose (task original) = some (candidate original `Version.{cut["priorTable"][0][0]} {cut["priorTable"][0][1]}) ∧
    present.policy.choose (task original) = some (candidate original `Version.{cut["currentTable"][0][0]} {cut["currentTable"][0][1]}) :=
  ⟨rfl,rfl⟩

#print axioms keys
#print axioms absence
#print axioms winners
'''
    # Equality checks the complete read. A small projection is used only for a
    # contradiction in the unequal case. Failure to distinguish blocks elaboration.
    if cut["expectDeclarationChange"]:
        text+='''
def mark (r : Binding.Read) : Option (String × Nat × Int) := do
  let f ← r.functions.head?
  let e ← returned f
  let tag : Nat × Int := match e with
    | .lit _ n => (1,n)
    | .binary _ _ _ (.lit _ n) => (2,n)
    | .cast _ _ (.member ..) => (3,0)
    | .cast _ _ (.unary ..) => (4,0)
    | _ => (5,0)
  pure (e.info.atLoc,tag.1,tag.2)

theorem changed :
    Binding.read present.program original.data.call.key ≠ Binding.read past.program original.data.call.key := by
  intro h
  have diff : mark (Binding.read present.program original.data.call.key) ≠
      mark (Binding.read past.program original.data.call.key) := by decide
  exact diff (congrArg mark h)

#print axioms changed
'''
    elif "declaration" in stages:
        text+='''
theorem unchanged :
    Binding.read present.program original.data.call.key = Binding.read past.program original.data.call.key := rfl

#print axioms unchanged
'''
    if "guard" not in stages:
        return text
    # Mutate the predecessor alone, leaving all current inputs and the
    # recorded answers untouched. Each contradiction uses a distinct read.
    other="OwnerDestroy.dtorB" if a else "Accumulator.getDef"
    text+=f'''
def inserted := {{ Pair.previous with funcs := Pair.previous.funcs ++ [{other}.fn] }}
def replaced := {{ Pair.previous with
  funcs := Pair.previous.funcs.set 2 {{ previous.fn with body := .skip }} }}

theorem nowPresent : ¬ Plan.Matches {{ past with program := inserted }} saved := by
  intro h
  have diff : 1 = 0 :=
    congrArg (fun t : (trace original).Inputs => t.2.2.1.functions.length) h.reads
  contradiction

theorem changedBody :
    replaced.funcs[2]?.map Func.name = some previous.key ∧
      ¬ Plan.Matches {{ past with program := replaced }} saved := by
  refine ⟨rfl,?_⟩
  intro h
  have diff : false = true :=
    congrArg (fun t : (trace original).Inputs =>
      (t.1.functions.head?.bind Observers.returned).isSome) h.reads
  cases diff

#print axioms nowPresent
#print axioms changedBody
'''
    reason=cut["expectFailedGuard"]
    if reason is None:
        text+='''
theorem guardOK : Plan.Matches present saved := ⟨settled _ _ _,rfl,rfl,rfl⟩

#print axioms guardOK
'''
    else:
        proof={
         "getter": "  exact changed (congrArg (fun t : (trace original).Inputs => t.1) h.reads)",
         "policy": """  have bad : present.policy ≠ past.policy := by decide
  exact bad (congrArg (fun t : (trace original).Inputs => t.2.2.2.1) h.reads)""",
         "lifetime": """  have e := congrArg (fun t : (trace original).Inputs => t.2.2.2.2.2) h.reads
  change Binding.read Pair.invB OwnerDestroy.dtorB.key = Binding.read Pair.previous OwnerDestroy.dtorB.key at e
  have bad : some false = some true :=
    congrArg (fun r => r.functions.head?.map Version.deleted) e
  cases bad"""}[reason]
        text+=f'''
theorem guardFails : ¬ Plan.Matches present saved := by
  intro h
{proof}

#print axioms guardFails
'''
    if "use" in stages:
        text+=f'''
theorem earlier : Plan.Matches past (receipt original) := ⟨settled _ _ _,rfl,rfl,rfl⟩
theorem matched : Plan.Matches present (receipt original) := by
  exact ⟨guardOK.sealed,guardOK.binds.trans earlier.binds,guardOK.subst.trans earlier.subst,
    guardOK.reads.trans earlier.reads⟩

theorem acquired : Plan.Checked (GetterPlan.law original) past saved := by
  have ok : Plan.Checked (GetterPlan.law original) past (receipt original) :=
    source{side}.revalidate earlier
  have h : saved = receipt original := by
    unfold saved
    rw [ok.binds,ok.subst,ok.reads,ok.fresh]
  rw [h]
  exact ok

theorem recovered : Goal{side} Pair.inv{side} getter.key := by
  have checked := acquired.use guardOK matched.binds
  have delivered : Delivered original (Binding.read Pair.previous original.data.call.key)
      (Pair.previous.records.filter (·.name == original.data.owner))
      (Binding.read Pair.previous original.absent) (past.policy.choose (task original)) := checked.2.2
  exact delivered.apply getter part Version.bound

#print axioms earlier
#print axioms matched
#print axioms acquired
#print axioms recovered
'''
    return text


def theorem(side,case,result,reused):
    """Fixed public endpoint, independent of the selected implementation."""
    unit=result["unit"]
    if result["outcome"]=="counterexample":
        namespace="Version.Ordered.At"+side
        actual = f"(.num {result['result']})" if side=="A" else "(Unique.ptr none)"
        promised = "(.num 3)" if side=="A" else "(Unique.ptr (some 7))"
        return f'''
open Version.Ordered in
theorem failure (i : Info) (vs : Stack) :
    To Pair.inv{side} (.live [.invoke i getter.key [0]] (.ptr receiver.loc :: vs) (state {namespace}.names))
      (.live [] ({actual} :: vs) (Method.padded (state {namespace}.names) 1)) ∧
    ({actual} : Value) ≠ {promised} := {namespace}.disagreement i vs

#print axioms failure

open Version.Ordered in
theorem comparison :
    Maintenance.Twice Pair.inv{side} getter.key receiver.loc {actual}
      (fun γ => tickets γ (assets receiver before)) (Supports {namespace}.names receiver before) :=
  {unit}
'''
    if case["wide"]:
        return '''
open Version.Ordered in
theorem comparison (s : Site) (x : Unique.Holding) :
    Maintenance.Twice Pair.invB getter.key s.loc (Unique.ptr (Unique.targetOf x))
      (fun γ => tickets γ (assets s x)) (Supports AtB.names s x) :=
  AtB.link s x
'''
    if side=="A":
        signature="""(s : Accumulator.Site) (n : Int) (bounded : Accumulator.Bound n) :
    Maintenance.Twice Pair.invA getter.key s.loc (.num n)
      (fun γ => Accumulator.own γ s n) (fun m => Accumulator.Supports m s)"""
        args,apply="s n bounded","s n ok bounded"
    else:
        signature="""(s : Unique.Site) (h : Unique.Holding) :
    Maintenance.Twice Pair.invB getter.key s.loc (Unique.ptr (Unique.targetOf h))
      (fun γ => tickets γ (OwnerDestroy.resources s h))
      (fun m => OwnerDestroy.Supports m s (Unique.targetOf h))"""
        args,apply="s h","s h ok"
    rhs=f"Version.link {args}" if not reused else f"""by
  apply Maintenance.twice
  intro m ok γ i k vs
  exact recovered m {apply} γ i [0] _ vs k rfl"""
    return f"\ntheorem comparison {signature} := {rhs}\n"


def arm_source(old,now,arm,cut,route,stages):
    side=now["case"][-1].upper()
    reads="guard" in stages or "declaration" in stages
    dependency="InvNegative" if now["getter"] in CHANGES and now["getter"]!="valid-substitute" else "InvOrders"
    text=f"import {dependency}\nimport InvArmPolicy\n"
    if reads:
        text+="import InvPrevious\nimport GetterPlan\n"
    text+="""
namespace Version.Arm
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library Observers
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
"""
    if reads:
        text+="open GetterPlan Theseus.Framework.Revalidate\n"
        text+=adjacent(side,cut,stages)
    text+=theorem(side,now,target(now),route=="typed-candidate")
    text+="\n#print axioms comparison\nend Version.Arm\n"
    return text


def audit_source(item,steps,cut):
    """Check actual transitive use of a typed match and independent direct comparison."""
    side=item["case"][-1].upper()
    target_=target(item)
    before=["GetterPlan","Pair.previous"]
    direct=["Version.link","Version.method","Version.observe","Version.selectedRead","Version.attempt"]
    require=[f"Pair.inv{side}","Maintenance.twice"]
    checks=[]

    def refs(names,n=2):
        return "["+",".join(chr(96)*n+x for x in names)+"]"

    def check(root,ban,want):
        checks.append(f"  checkPass env {refs([root])} {refs(ban,1)} {refs(want)}")

    if "use" in steps:
        check("Version.Arm.comparison",direct+target_["orders"],require+[
            "GetterPlan.source"+side,"Theseus.Framework.Revalidate.Plan.Checked.use",
            "Theseus.Framework.Revalidate.Plan.Checked.revalidate",
            "Theseus.Framework.Revalidate.Plan.coverage","Version.Arm.recovered","Version.Arm.matched",
            "Version.Arm.acquired","Version.Arm.earlier","Version.Arm.guardOK","Pair.previous","Version.bound"])
    else:
        check("Version.Arm.comparison",before+target_["orders"],require+[target_["unit"]])
    if target_["witness"]:
        check("Version.Arm.failure",before+target_["orders"],[target_["witness"],"Pair.inv"+side])
    for order,positive in zip(("AB","BA"),target_["orders"],strict=True):
        check(positive,before+direct,["Pair.inv"+order,"Maintenance.twice"])
    if set(steps).isdisjoint(["guard","declaration"]):
        checks.insert(0,"  unless !(env.contains `GetterPlan.sourceA) && !(env.contains `Pair.previous) do\n"
                         "    throwError \"unrequested predecessor in scope\"")
    # No revalidation in direct comparisons. Require the previous and
    # current inputs at the specific comparison when a filter was run.
    reads=not set(steps).isdisjoint(["guard","declaration"])
    if reads:
        both=[f"Pair.inv{side}","Pair.previous"]
        check("Version.Arm.keys",direct,both)
        if "guard" in steps:
            for name in ("nowPresent","changedBody"):
                check("Version.Arm."+name,direct,["Version.Arm.saved","Pair.previous"])
            refusal=cut["expectFailedGuard"]
            check("Version.Arm.guardFails" if refusal else "Version.Arm.guardOK",
                  direct,both+["Version.Arm.saved"])
        if "declaration" in steps:
            name="changed" if item["edits"][-1] in (*CHANGES,"change-layout") else "unchanged"
            check("Version.Arm."+name,direct,both)
    audited=["InvArm"]+(["InvPrevious","GetterPlan"] if reads else [])
    return """import InvArm
import tests.framework.AuditModules
open Lean Theseus.Tests
set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env """+refs(audited,1)+""" [] [``Version.Arm.comparison]
"""+"\n".join(checks)+"\n"


EDITS={
    "edit-a":("rename-binder","move-site","same-signature-operator","reachable-definition",
              *POLICIES,"flags",*CHANGES),
    "edit-b":("rename-binder","move-site","add-local-and-charge","change-layout",
              "change-destructor-or-exception",*CHANGES),
}
OMIT=("InvCurrent","InvAudit","InvEvidence")


def material(now,old,steps,source,audit):
    # Existing InvCurrent compares with the original observer. Exclude this
    # route even in the other arms so it cannot contaminate current resolution.
    units=now["translations"]
    native=[r["module"] for r in units]
    side=now["case"][-1].upper()
    same(native,["Inv"+side,"InvAB","InvBA"],"native order")
    selected=[m for m in now["importOrder"] if m not in OMIT]
    same(selected[:3],native,"native prefix")
    need(len(set(selected))==len(selected),"duplicate module")
    need("InvPolicyAudit" in selected,"missing current policy audit")
    need(("InvImport" in selected)==now["policy"]["different-import"],"import toggle")
    need(("InvNegative" if target(now)["witness"] else "InvOrders") in selected,"missing application")
    sources={m+".lean":now["lean"][m+".lean"] for m in selected[3:]}
    for content in sources.values():
        for line in content.splitlines():
            if line.startswith("import "):
                need(set(line.split()).isdisjoint((*OMIT,"GetterPlan","InvPrevious","InvArm")),
                     "historical proof in direct inputs")
    sources["InvFreshAudit.lean"]=direct_evidence(now,selected)
    selected.extend(["InvFreshAudit","InvArmPolicy"])
    sources["InvArmPolicy.lean"]=registration(now)
    prev=None
    if "guard" in steps or "declaration" in steps:
        # Disjoint cwd, stable relative include paths, new module and symbol.
        prev=deepcopy(old["translations"][0])
        prev.update(module="InvPrevious",program="Pair.previous")
        selected.append("InvPrevious")
    sources.update({"InvArm.lean":source,"InvArmAudit.lean":audit})
    selected.extend(["InvArm","InvArmAudit"])
    # Span misses observe the prior declaration bytes only. No old tree,
    # registry, Lean support from GetterPlan, or opaque object for this path.
    span_pins=None
    if "span" in steps:
        span_pins=[spans(x)["getter"] for x in (old,now)]
    return dict(compile=selected,previous=prev,units=units,sources=sources,
                current=now["files"],prior=old["files"] if prev else None,
                span=span_pins,options=now["policy"])


def directions(bundle):
    """Yield (review, worker material) from a trusted, newly reconstructed b1_changes.plan triple."""
    scope,seeds,items=bundle
    same(scope["schema"],"theseus.b1-invalidation-scope/1","scope")
    same((scope["bound"],scope["status"],scope["acceptance"]), ([], "planning-only",False),"status")
    roles=scope["roles"]
    same(len(roles),152,"slot count")
    revision=roles[0]["reservation"]["revision"]
    need(type(revision) is str and re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}",revision),"revision")
    files=seeds["edit-a","independent"]["files"]
    same(pin(files),HEADERS,"reviewed headers")
    same(len(seeds),4,"seeds")
    same(len(items),38,"edits")
    i=0
    for case,edits in EDITS.items():
        for history in ("independent","chronological"):
            seed=seeds[case,history]
            side=case[-1].upper()
            state=dict(files=files,roots=changes.versions.BASE[side][1].copy(),
                       policy=dict.fromkeys(POLICIES,False),getter="original")
            same(seed,changes.versions.version(state,case,history,[],None),"seed")
            previous={}
            for j,edit in enumerate(edits):
                now=items[case,history,edit]
                same(now,changes.versions.selected(files,side,history,edit),"generated version")
                for unit in now["translations"]:
                    changes.paths(unit,now["files"])
                cumulative=history=="chronological"
                old=items[case,history,edits[j-1]] if cumulative and j else seed
                same([now["case"],now["history"],now["edits"],now["predecessor"]],
                     [case,history,list(edits[:j+1]) if cumulative else [edit],old["input"]],"input history")
                need(now["input"]!=old["input"],"no change")
                cut=decision(old,now)
                for order,arm in enumerate(ARMS):
                    info=roles[i]
                    i+=1
                    key=info["key"]
                    slot=info["slot"]
                    if not order:
                        fresh=key
                    identity=dict(row="invalidation",case=case,edit=edit,history=history,size=None,
                                  trial=1,protocol="ordered",arm=arm,order=order,output="first")
                    same([key,slot["slot"],info["reservation"]["keys"]],
                         ["slot/"+pin(identity),pin(identity),[key]],"key")
                    for name,x in identity.items():
                        same(slot[name],x,"arm "+name)
                    same([slot["lane"],slot["controls"],slot["replay"],info["charge"]],
                         ["serial",["revalidation:"+x for x in CHECKS],"operation revalidate parent client link".split(),
                          "receipts policy dependencies negative-lookups".split()],"obligations")
                    same(slot,dict(**identity,controls=changes.CONTROLS,slot=pin(identity),
                         replay=changes.REPLAY,lane="serial",policy=POLICY,cohort="maintenance",
                         condition=None,input="domain-assisted"),"reviewed matrix slot")
                    owner=dict(policy=pin(slot),lane="serial",revision=revision)
                    same(info["reservation"],dict(keys=[key],revision=revision,policy=pin([owner]),
                         lane="serial",condition=None),"reservation")
                    expected=previous.get(arm) if cumulative else None
                    same([info["ordinal"],info["comparator"],info["predecessor"],info["before"],info["after"]],
                         [j,fresh,expected,old["input"],now["input"]],"same-arm identity")
                    previous[arm]=key
                    route,steps=strategy(arm,cut,old,now)
                    source=arm_source(old,now,arm,cut,route,steps)
                    audit=audit_source(now,steps,cut)
                    work=material(now,old,steps,source,audit)
                    work["owner"]=key
                    review=dict(role=info,expected=cut,filters=steps,proposal=route,target=target(now),
                                program=pin(work),modules=work["compile"],
                                parentDisposition="reconstruct-required",needsOldImport=work["previous"] is not None,
                                cacheInput=None if arm=="fresh" else
                                  dict(case=case,history=history,arm=arm,after=old["input"],slot=expected))
                    review["reports"]=reports(review)
                    yield review,work


def controller(bundle):
    return dict(schema="theseus.b1-invalidation-getters/2",ordered=[row for row,_ in directions(bundle)],
                missing=list(UNRESOLVED),bound=[],acceptance=False)


def commands(row,work,run,tools):
    """Static (cwd, stage, argv) descriptors. Paths belong to the external supervisor."""
    same(row["program"],pin(work),"worker material")
    same(row["role"]["key"],work["owner"],"worker identity")
    run=PurePosixPath(run)
    need(run.is_absolute() and ".." not in run.parts and run.name==row["role"]["slot"]["slot"],
         "unisolated role root")
    for name in ("importer","lean","checker"):
        path=PurePosixPath(tools[name])
        need(path.is_absolute() and str(path)==tools[name] and ".." not in path.parts,
             "tool path")
    here=run/"current"
    for unit in [*work["units"],*([work["previous"]] if work["previous"] else [])]:
        cwd=run/"prior" if unit["module"]=="InvPrevious" else here
        out=unit["module"]
        argv=[tools["importer"],"import",unit["source"],str(here/(out+".lean")),
              "--name",unit["program"],"--library","--declarations",
              *(flag for root in unit["roots"] for flag in ("--include",root))]
        yield str(cwd),"write-"+out,[*argv,"--write"]
        yield str(cwd),"read-"+out,argv
    for name in work["compile"]:
        yield str(here),name,[tools["lean"],"-j1","-DElab.async=false","-R",str(here),
                           "-o",str(here/(name+".olean")),str(here/(name+".lean"))]
    yield str(here),"kernel",[tools["checker"],"-v",*work["compile"]]


def registration(now):
    # Run before introducing any old import. Capture the full domain-local
    # instance order as well as the higher precedence scoped VC rule.
    cfg=now["policy"]
    attr=cfg["different-attribute"]
    entries=policy(now)[int(attr):]
    expected="["+",".join(f"(`Version.{name},{priority})" for name,priority in entries)+"]"
    scope="attribute [local instance high] localRead\n" if cfg["different-instance"] else ""
    if attr:
        scope+="attribute [local cpp_vc_rule] selectedRead\n"
    return f"""import InvPolicyAudit
namespace Version
section
{scope}
open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let t := mkApp (mkConst ``Solver) (mkConst ``ReadVC)
  let rules := (← labelled `cpp_vc_rule).toList
  let mut entries : List (Name × Nat) := []
  for it in (← SynthInstance.getInstances t) do
    let some n := it.val.constName? | throwError "unexpected instance expression"
    let some pr ← getInstancePriority? n | throwError "missing priority"
    entries := (n,pr) :: entries
  let winner ← synthInstance t
  let expected : List (Name × Nat) := {expected}
  unless entries == expected && winner.constName? == some `Version.{entries[0][0]}
      && rules == {"[`Version.selectedRead]" if attr else "([] : List Name)"} do
    throwError "current getter scope changed {{rules}} {{entries}}"
  unless (← getEnv).contains `Version.importedRead == {str(cfg['different-import']).lower()} do
    throwError "unexpected imported read"
end
end Version
"""


def reports(row):
    names=[]
    if row["needsOldImport"]:
        names.extend(["keys","absence","winners"])
        if row["expected"]["expectDeclarationChange"]:
            names.append("changed")
        elif "declaration" in row["filters"]:
            names.append("unchanged")
        if "guard" in row["filters"]:
            names.extend(["nowPresent","changedBody"])
            names.append("guardFails" if row["expected"]["expectFailedGuard"] else "guardOK")
        if "use" in row["filters"]:
            names.extend(["earlier","matched","acquired","recovered"])
    if row["target"]["witness"]:
        names.append("failure")
    return ["Version.Arm."+x for x in names+["comparison"]]


def direct_evidence(case, selected):
    """Preserve the full direct audits without importing the old baseline comparison."""
    if case["getter"]!="original":
        return changes.evidence(case)
    # Mirrors just the three independent direct branches of current_evidence.
    # InvCurrent, InvAudit and GetterPlan would import the baseline comparator.
    side=case["case"][-1].upper()
    names=[m for m in selected if m!="InvPolicyAudit"]
    current=changes.roots(case)
    roots=[name for m in names for name in current[m]]
    def refs(values):
        return "["+",".join(changes.TICK+x for x in values)+"]"
    modules="["+",".join(chr(96)+m for m in names)+"]"
    checks=[]
    for unit in (side,"AB","BA"):
        head="Ordered.At"+unit+"." if unit!=side or case["wide"] else ""
        ban=["Ordered.At"+o+".link" for o in ("AB","BA") if o!=unit]
        expected=["Pair.inv"+unit,"Maintenance.twice","Method.observe"]
        direct=["lookup","observe","attempt","selectedRead"]
        if head:
            expected+=[head+"run","Ordered.twice","Ordered.indexed"]
        if unit==side:
            expected+=direct+([] if head else ["method"])
        else:
            ban+=direct
        checks.append("  checkPass env "+refs([head+"link"])+" "+refs(ban)+" "+refs(expected))
    return f"""import InvOrders
import tests.framework.AuditModules
namespace Version
open Theseus Theseus.Tests Theseus.Library Theseus.Logic Lean
set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env {modules} [`GetterPlan,`Pair.previous] {refs(roots)}
{chr(10).join(checks)}
end Version
"""


def claim(row):
    """The worker reports only the chosen getter route. No grant of a completed job."""
    return dict(arm=row["role"]["slot"]["arm"],route=row["proposal"],filters=row["filters"],
                cache=row["cacheInput"],endpoint=row["target"],reports=row["reports"])


def arm_output(row,raw):
    lines=raw.splitlines()
    same(len(lines),len(row["reports"]),"assumption count")
    for name,line in zip(row["reports"],lines,strict=True):
        p=re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        need(p and p[1]==name,"assumption identity")
        if p[3]:
            actual=p[3].split(", ")
            need(len(set(actual))==len(actual) and set(actual)<=
                 {"propext","Classical.choice","Quot.sound"},"unexpected assumption")


def envelope(unit,raw,files):
    """Bind a complete current translation. A valid envelope is not a translation proof."""
    need(type(raw) is str,"expected native text")
    return changes.native_text(unit,raw,files)


def contents(e):
    return {k:e[k] for k in ("body","declarations")}


def compare_current(bundle,events,seed_native):
    """Compare already authenticated observations, never execute a descriptor.

    seed_native maps each seed-consuming slot key to its own pre-edit
    standalone native text. No seed is admitted for a fresh arm, a source
    miss, or a chronological role with an immediately preceding slot.
    """
    checked=[]
    scope,seeds,versions=bundle
    same(len(events),len(scope["roles"]),"complete observations")
    prior_by_key={}
    anchors={}
    roots=set()
    for (row,work),event in zip(directions(bundle),events,strict=True):
        entry=row["role"]
        slot=entry["slot"]
        same(sorted(event),sorted(("key","program","claim","native","stdout")),"observation fields")
        same([event["key"],event["program"]],[entry["key"],row["program"]],"report identity")
        same(event["claim"],claim(row),"getter claim")
        case,h=slot["case"],slot["history"]
        now=versions[case,h,slot["edit"]]
        outputs=event["stdout"]
        same(sorted(outputs),sorted(work["compile"]),"compiler coverage")
        native=event["native"]
        keys=[u["module"] for u in work["units"]]+(["InvPrevious"] if work["previous"] else [])
        same(sorted(native),sorted(keys),"native roster")
        current={u["module"]:envelope(u,native[u["module"]],work["current"]) for u in work["units"]}
        main=work["units"][0]["module"]
        previous=anchor=None
        if work["previous"]:
            raw=native["InvPrevious"]
            need(type(raw) is str,"expected previous text")
            previous=changes.translation_envelope(work["previous"],raw,work["prior"],"Pair.previous")
            predecessor=entry["predecessor"]
            if predecessor is None:
                root=entry["key"]
                need(root in seed_native,"missing seed")
                unit=seeds[case,h]["translations"][0]
                original=envelope(unit,seed_native[root],work["prior"])
                same(original,anchors.setdefault(case,original),"inconsistent seed")
                roots.add(root)
            else:
                # Explicitly compare the immediately preceding current output,
                # including all declarations. Never edit generated source text.
                original=prior_by_key[predecessor]
            same(contents(previous),contents(original),"adjacent translation")
            anchor=dict(seed=predecessor is None,slot=predecessor or entry["key"],standalone=original)
        prior_by_key[entry["key"]]=current[main]
        for mod in work["compile"]:
            need(type(outputs[mod]) is str,"expected compiler output")
            if mod in ("InvPrevious","InvArmPolicy","InvArmAudit","InvFreshAudit"):
                same(outputs[mod],"","unexpected diagnostic")
            elif mod=="InvArm":
                arm_output(row,outputs[mod])
            else:
                changes.output(now,mod,outputs[mod])
        basis=dict(native=current,target=row["target"],observations={
            k:v for k,v in outputs.items() if k not in ("InvPrevious","InvArm","InvArmAudit")})
        if slot["arm"]=="fresh":
            reference=basis
        else:
            same(basis,reference,"fresh observation")
        checked.append(dict(key=entry["key"],program=row["program"],common=pin(basis),current=current,
                            previous=previous,anchor=anchor,claim=claim(row)))
    same(sorted(seed_native),sorted(roots),"seed roster")
    return dict(compared=checked,bound=[],acceptance=False)


COUNTERS=("termDependencies","conservativeInvalidations","misses","obsoleteHints",
          "retriedPlans","newProofs","checkedSubstitutions","failures")


def review_costs(bundle,logs):
    """Partition externally authenticated interval leaves, including failed attempts.

    raw is the digest of a distinct underlying leaf record, including its
    owner and timing, never merely a digest of the command's printed text.
    Missing submeasurements remain unknown. No derived speedup or score.
    """
    same(len(logs),len(bundle[0]["roles"]),"accounting coverage")
    observations=[]
    end=0
    seen=set()
    for (row,_),record in zip(directions(bundle),logs,strict=True):
        same(sorted(record),sorted(("key","program","events","counters")),"record fields")
        same([record["key"],record["program"]],[row["role"]["key"],row["program"]],"accounting owner")
        charges=row["role"]["charge"]
        events,counts=record["events"],record["counters"]
        same(sorted(counts),sorted(COUNTERS),"counter inventory")
        need(all(x is None or type(x) is int and x>=0 for x in counts.values()),"bad counter")
        need(type(events) is list and events,"missing leaf events")
        totals={}
        failed=[]
        for e in events:
            same(sorted(e),sorted(("stage","startNs","endNs","cpuNs","hb","exit","raw")),"event shape")
            stage=e["stage"]
            need(stage in STAGES,"unpriced work")
            need(all(type(e[f]) is int and e[f]>=0 for f in ("startNs","endNs","cpuNs","hb"))
                 and type(e["exit"]) is int,"bad measure")
            need(e["endNs"]>e["startNs"]>=end,"overlapping or empty accounting")
            end=e["endNs"]
            raw=changes.pin(e["raw"])
            need(raw not in seen,"repeat charge")
            seen.add(raw)
            delta=totals.setdefault(stage,[0,0,0])
            delta[0]+=end-e["startNs"]
            delta[1]+=e["cpuNs"]
            delta[2]+=e["hb"]
            if e["exit"]!=0:
                failed.append([stage,e["exit"],raw])
        observations.append(dict(key=record["key"],program=row["program"],byStage=totals,failed=failed,
                                 counters=counts,unmeasured=[k for k,v in counts.items() if v is None],
                                 chargeGaps=[c for c in charges if c not in totals],
                                 unobserved=sorted(set(STAGES)-set(totals))))
    return dict(records=observations,columns=["elapsedNs","cpuNs","rawHeartbeats"],
                bound=[],acceptance=False)
