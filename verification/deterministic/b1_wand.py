"""Same loan and effect, either handwritten or inferred return chain."""
import re
import b1_match as m
import b1_projection as b
from b1_projection import ROOT, need, same, digest

POLICY="a1f8f655cc851c60e3836a0f661617a5582ceb0bff7cc69d2affca7fb2911384"
EXPLICIT,AUTO="explicit","automatic"
GATE="list-gate"
NS="Theseus.Tests.Wand"
STORE="tests/framework/ResourceLaws.lean"
ALT=m.GUARD+"Alternatives.lean"
LAW=m.FF+"ResourceLaws.lean"
PINS={STORE:"c86c3ec6e997cea7a6abfa216143e5dd985a739ae956560d6d836848aafee192",
      ALT:"6f524bb73e00c990a2ada7474e218dbad19ab2e928feb3c0370549a06447c476"}
TRACE="set_option theseus.traceSpatial true in\n"
FW="Theseus.Framework."
TAKE=FW+"Take."
RETURN=TAKE+"restore"
ROLE=FW+"ResourceLaw."
INPUT,AUDIT=m.INPUT,"WandAudit"
METER=m.GUARD+"Audit.lean"


def read(path):
    if path not in PINS:
        return m.checked(path)
    same(digest(ROOT/path),PINS[path],"wand template "+path)
    return (ROOT/path).read_text()


def owner(site):
    return "GuardPop" if site==GATE else NS


def returns(arm):
    return (TRACE if arm==AUTO else "")+"""theorem restore {β : Type} (y : Int) (A : Int → Assertion)
    (B C : β → Assertion) (f : Int → β) :
    A y ∗ ((∀ b, B b -∗ C b) ∗ (∀ z, A z -∗ B (f z))) ⊢ C (f y) := by
"""+("  cpp_reserve\n\n" if arm==AUTO else """  iintro ⟨X,H,K⟩
  ihave U := K $$ %y X
  iapply H $$ %(f y) U

""")


def through():
    header=m.clip(read(LAW),"theorem storeThrough ","  intro k vs")
    return ("section\nvariable {B : Type} {P : Assertion} {n v : Int}\n"+
            m.replace(header,"theorem storeThrough ","theorem through ")+"""  intro k vs
  apply ResourceLaw.Checked.close
    (ResourceLaw.storeChecked (γ := γ) (g := g) (n := n) (i := i) rhs lhs) take
  intro e out w y h
  obtain ⟨exit,rfl⟩ := h.possible
  exact (restore _ (integer γ a g) mid whole f).trans
    (sep_intro_emp_valid_left (pure_intro ⟨exit,h.step,h.observed⟩) .rfl)
end

""")


def store(site,arm):
    ref=read(STORE)
    top="import Theseus.Framework.SpatialPlan\nimport Theseus.Library.Unique.Record\n\n"
    top+=f"noncomputable section\nnamespace {NS}\n"+m.clip(ref,"open Framework","/-- Split")
    outer=m.RECIPES[site][1]
    proof=m.clip(ref,"theorem "+outer,"theorem pointeeStore" if site=="borrow" else "\nsection\n")
    proof=m.replace(proof,"ResourceLaw.storeThrough","through")
    return dict(context=top,recovery=returns(arm),bridge=through(),indexed=proof,
                reports=m.prints(["restore","through",outer])+"end "+NS+"\n")


def controls():
    return f"""import {INPUT}
namespace {NS}
open Framework Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem linear {{β : Type}} (y : Int) (A : Int → Assertion)
    (B C : β → Assertion) (f : Int → β) :
    A y ∗ ((∀ b, B b -∗ C b) ∗ (∀ z, A z -∗ B (f z))) ⊢ C (f y) := by
  fail_if_success
    have : A y ∗ ((∀ b, B b -∗ C b) ∗ (∀ z, A z -∗ B (f z))) ⊢ C (f y) ∗ C (f y) := by
      cpp_reserve
  exact restore y A B C f

theorem missing {{β : Type}} (y : Int) (A : Int → Assertion)
    (B C : β → Assertion) (f : Int → β) :
    A y ∗ ((∀ b, B b -∗ C b) ∗ (∀ z, A z -∗ B (f z))) ⊢ C (f y) := by
  fail_if_success
    have : A y ∗ (∀ b, B b -∗ C b) ⊢ C (f y) := by cpp_reserve
  fail_if_success
    have : A y ∗ (∀ z, A z -∗ B (f z)) ⊢ C (f y) := by cpp_reserve
  exact restore y A B C f

#print axioms linear
#print axioms missing
end {NS}
"""


def pop(arm):
    parts=m.guard("GuardPop","bounded")
    del parts[m.CTRL]
    source=parts[INPUT]
    sig=TRACE+m.sig(source,"restore")
    old=sig+"  cpp_reserve\n"
    manual=m.clip(read(ALT).split("namespace GuardPop\n")[1],"    iintro ⟨⟨R,X⟩,B,A⟩","theorem byScan")
    manual="".join(line[2:] for line in manual.splitlines(True) if line.strip())
    close=old if arm==AUTO else sig.removeprefix(TRACE)+manual
    parts[INPUT]=m.replace(source,old,close)
    return parts


def sections(site,arm):
    if site!=GATE:
        return store(site,arm)
    src=pop(arm)[INPUT]
    start=src.index((TRACE if arm==AUTO else "")+"theorem restore ")
    end=src.index("structure Route ")
    return dict(context=src[:start],recovery=src[start:end],indexed=src[end:])


def recipe(site,arm):
    roots=[]
    if site==GATE:
        roots.append((m.occurrence("GuardPop.extract"),m.RECIPES[site][0],0,"0.0 0.1"))
    if arm==AUTO:
        paths="0.0.0 0.0.1 0.1.0 0.1.1" if site==GATE else "0.0 0.1.0 0.1.1"
        roots.append((m.occurrence(owner(site)+".restore"),[],2,paths))
    return roots


def references(site,arm):
    refs=m.references(site)[:-1] if site==GATE else []
    return refs+[(owner(site)+".restore",RETURN,2 if arm==AUTO else 0)]


def checkscript(site,arm,parts):
    fam=owner(site)
    top="".join("import "+mod+"\n" for mod in [*parts,"tests.framework.AuditParts"])
    top+="namespace WandAudit\nopen Lean Theseus Tests Framework\n"
    top+=m.clip(read(METER),"private def count","private def arms")
    top+="set_option maxHeartbeats 16000000\nrun_meta do\n  let env ← getEnv\n"
    for root,constant,times in references(site,arm):
        top+=f"  uses ``{root} [(``{constant},{times})]\n"
    active=[RETURN] if arm==AUTO else []
    blocked=[ROLE+"storeThrough",TAKE+"closeThrough",TAKE+"restoreThrough",
             "Theseus.Applications.Spatial","Theseus.Tests.ResourceLaws","Theseus.Tests.SpatialPlan",
             "Theseus.Applications.Lists.pop","GuardPop.byHand","GuardPop.manual"]
    blocked+=[] if arm==AUTO else [RETURN]
    top+=f"  let excluded := {m.names(blocked)}\n"
    top+=f"  checkPass env [``{fam}.restore] excluded {m.names(active,'``')}\n"
    if site==GATE:
        top+="""  checkPass env [``GuardPop.extract] [``GuardPop.restore]
    [``GuardPop.lendOutput,``GuardPop.lendCell]
  let cut := [``GuardPop.consume,``GuardPop.extract,``GuardPop.restore,``Take.rule,
    ``Automatic.Table.perm,``Automatic.Frame.update,``Automatic.Right.short,``Automatic.Right.more,
    ``GuardPop.routed,``Library.IntList.Spec]
  let noWitness := [``GuardPop.witness,``GuardPop.disposal,``Theseus.run,``Logic.adequacy]
  checkPass env [``GuardPop.client]
    (`Theseus.Applications.Nodes :: ``GuardPop.complete :: excluded ++ noWitness) cut
  checkPass env [``GuardPop.complete] (excluded ++ noWitness)
    (``GuardPop.client :: ``GuardPop.header :: ``Applications.Nodes.implementation :: cut)
  checkPass env [``GuardPop.answer] excluded [``GuardPop.complete,``GuardPop.verified,``GuardPop.witness]
  checkPass env [``GuardPop.witness,``GuardPop.disposal] [``GuardPop.client,``Logic.VerifiedMain]
    [``Library.Execution.completed,``OutcomeOf]
  checkPass env [``GuardPop.noReturn] [] [``Logic.Indexed.stale]
"""
        need_roots=["GuardPop.outputOnlyOnce","GuardPop.noReturn","GuardPop.consumed","GuardPop.answer"]
    else:
        roots=[fam+".restore",fam+".through",m.RECIPES[site][0][0],ROLE+"Checked.close",
               ROLE+"storeChecked",TAKE+"exposeThrough",TAKE+"rule","Theseus.Logic.Indexed.Expression.assign"]
        root=NS+"."+m.RECIPES[site][1]
        top+=f"  checkPass env [``{root}] excluded {m.names(roots,'``')}\n"
        need_roots=[root,NS+".linear",NS+".missing"]
    # Controls may invoke the planner deliberately, even in the explicit arm.
    top+=f"  checkParts env [`{INPUT}] excluded [``{fam}.restore]\n"
    top+=f"  checkParts env {m.names(parts)} [] {m.names(need_roots,'``')}\n"
    return top+f'  logInfo "checked return chain {site} {arm}"\nend WandAudit\n'


class Wand(b.Adapter):
    ROW,SELF="wand",b.BASE+"b1_wand.py"
    SITES,ARMS,POLICY=["borrow","owned",GATE],[EXPLICIT,AUTO],POLICY
    MEASURED,AUDIT=INPUT,AUDIT

    def support(self):
        return m.dependencies()

    def endpoints(self,slot):
        site=slot["case"]
        ns=owner(site)+"."
        if site==GATE:
            return dict(law=m.RECIPES[site][0],take=[ns+"extract",ns+"restore"],
                        indexed=[ns+n for n in ("consume","client","complete","verified","answer")])
        return dict(law=[m.RECIPES[site][0][0],ROLE+"storeChecked"],
                    take=[TAKE+"exposeThrough",ns+"restore"],indexed=[ns+"through",ns+m.RECIPES[site][1]])

    def controls(self,slot):
        if slot["case"]==GATE:
            return {"proof:wand-twice":["GuardPop.outputOnlyOnce"],
                    "proof:missing-token":["GuardPop.outputOnlyOnce"],
                    "proof:restore-retired":["GuardPop.consumed","GuardPop.noReturn"]}
        return {"proof:wand-twice":[NS+".linear"],"proof:missing-token":[NS+".missing"]}

    def design(self,folder,slot,deps):
        site,arm=slot["case"],slot["arm"]
        texts=(pop(arm) if site==GATE else
               {INPUT:"".join(store(site,arm).values()),"WandControl":controls()})
        texts[AUDIT]=checkscript(site,arm,list(texts))
        case=b.graph(folder,texts,deps,AUDIT)
        m.boundaries(site,case,texts)
        first=b.links.restrict(INPUT,case["graph"],case["native"])["order"]
        same(case["order"][:len(first)],first,"open proof order")
        return texts,case

    def inputs(self,case,slot,texts):
        files={p["path"] for p in case["graph"].values() if p["path"] in m.PINS}
        files.update([METER,LAW])
        if slot["case"]==GATE:
            files.update(m.archives(GATE))
            files.update(m.UNITS["GuardPop"][2:4])
            files.add(ALT)
        else:
            files.add(STORE)
        for f in files:
            read(f)
        return files|{b.BASE+"b1_match.py"}

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"ordered module logs")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        site,arm=slot["case"],slot["arm"]
        claims,traces={},[]
        for mod,src in texts.items():
            if mod==AUDIT:
                continue
            names=[owner(site)+"."+s for s in re.findall(r"^#print axioms (\S+)$",src,re.M)]
            need(names,"missing printout")
            rows,claims[mod]=m.parse(logs[mod],names)
            if mod==INPUT:
                traces=rows
            else:
                same(rows,[],"extra search outside input")
        costs={}
        want={origin:(laws,closed,paths) for origin,laws,closed,paths in recipe(site,arm)}
        for row in traces:
            need(type(row) is dict and row.get("root") in want,"unknown or duplicate trace")
            origin=row["root"]
            laws,closed,paths=want.pop(origin)
            used=m.leaf(row,origin,"bounded",laws,closed)
            m.stock(origin,used,paths)
            costs[origin]=row["tried"]
        need(not want,"missing trace")
        marks=[f"{n} uses {k} {num} times" for n,k,num in references(site,arm)]
        audit=logs[AUDIT].splitlines()
        same(audit[:len(marks)],marks,"syntactic uses")
        same(audit[-1:],["checked return chain "+site+" "+arm],"absence and dependencies")
        for line in audit[len(marks):-1]:
            hit=re.fullmatch(r"proof occurrence (.+) in (\S+) also resolves in (\S+)",line)
            need(hit and hit[2] in set(texts)-{AUDIT} and hit[3]!=hit[2],"duplicate metadata")
        return dict(proofs=claims,attempts=costs,terms=audit,recipes=traces)

    def prices(self,case,slot,texts,raw):
        out=b.partition(case,texts,INPUT,raw,references=self.inputs(case,slot,texts))
        parts=sections(slot["case"],slot["arm"])
        same("".join(parts.values()),texts[INPUT],"charge spans")
        out["withinApplication"]={k:b.n.lex(t,".lean") for k,t in parts.items()}
        same(sum(out["withinApplication"].values()),out["tokens"]["application"],"charge conservation")
        return out


assign=Wand()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
