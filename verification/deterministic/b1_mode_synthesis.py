"""Synthesize a generic ticket law and consume it at reversal and a split segment."""
from hashlib import sha256
import re

import b1_mode_pure as common
import b1_mode_views as views
from b1_mode_search import checks, reports, source, uses

need,library=common.need,common.library
SELF=common.BASE+"b1_mode_synthesis.py"
BASE="tests/framework/synthesis/"
PARSER=common.BASE+"b1_linked_infer.py"
STAMP="ffc9ecf3d4f1dcf4aa4faa7b2c1d82ab2e99d94258cfd8021f4003ab9438556f"
CHAIN=views.BASE
HELPERS=["AuxiliaryCases","AuxiliaryReverse","AuxiliaryChecksum","ChainCompareLaw",
         "ChainCompareCaller","links/TurnAssisted"]
MODE,FAMILY="synthesis","list"
SEED=122104
HEADER,LIBRARY=views.HEADER,views.LIBRARY
LOCAL,FLAGS,NATIVE=views.LOCAL,views.FLAGS,views.NATIVE
SDK=[s for s in views.SDK if s!="Theseus.Framework.RecursiveView"]+["Theseus.Framework.AuxiliaryMode"]
FILES=[SELF,PARSER,views.SELF,HEADER,LIBRARY,CHAIN,*(s.replace(".","/")+".lean" for s in SDK),
       "Theseus/Framework/Auxiliary.lean","Theseus/Applications/ChainTurn.lean",
       "Theseus/Applications/ChainCallerAction.lean","Theseus/Applications/ChainCallerFinish.lean",
       *(BASE+m+".lean" for m in HELPERS)]
ORDER=dict(Program=[],Open=["Program"],Link=["Program","Open"],Witness=["Program"],
           Checks=["Program","Open","Link","Witness"])
EDGES=[(0,16,1),(1,10,2),(2,3,0),(3,230,8),(3,0,0)]
SHRINK=(1,230,8)
SAMPLE_COUNT=256
SHAPES=list(range(4))
NODES=100_000_000
CHECKS=["stale-source","changed-declaration","stale-header","reject_alias","reject_wrong_result",
        "staleWord","strict","wrongOrientation","noOverlap"]
REPORTS=dict(Open=("Campaign",["caller"]),
             Link=("Campaign",["header","discovered","operation","body","linked","verified","safe","parts"]),
             Witness=("Campaign",["witness","disposal"]),
             Checks=("Campaign",["exactResult",*CHECKS[3:]]))
CONFIG=dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shapes=SHAPES,
            shrink=SHRINK,checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,
            bodyClass="assisted",rows=["lemma"],sampleCount=SAMPLE_COUNT,nodes=NODES,
            flags=list(FLAGS),layout="second receiver constructed first and destroyed last",
            rule="Campaign.operation",mechanism="cpp_aux",trace=STAMP,candidate=3,
            caller="Campaign.caller",link="Campaign.linked",safety="Campaign.safe",
            witness="Campaign.disposal",observation="Campaign.exactResult")
domain=views.domain
cut=views.cut


def oracle(value):
    """Construction order is b,a while first allocations remain a,b."""
    s,n,k=domain(value)
    x=2 if s&1 else 0
    head,remaining=(x+1 if x else 2),x
    if not s&2:
        head,remaining=remaining,head
    events=[["acquire",0],["acquire",1]]
    if s&1:
        events.extend([["release",0],["acquire",2]])
    events.extend([["acquire",3 if s&1 else 2],["release",head],["release",remaining],["release",1]])
    return dict(domain="disjoint lists, distinct output, successful node allocations",
                inputs=[n+j*k for j in range(4)],empty_output=n,inventory=events,
                allowed=[n+(3 if s&2 else 1)*k])


def diversity(sample):
    need({x[0] for x in sample}==set(SHAPES) and {x[2] for x in sample}==set(range(9)) and
         len({str(oracle(x)["inventory"]) for x in sample})==4,"missing synthesis layouts")


def swapped(old,model):
    class EarlierSecond(type(old)):
        def source(self):
            text=super().source()
            pair="  IntList a;\n  IntList b;"
            need(text.count(pair)==1,"declaration order")
            return text.replace(pair,"  IntList b;\n  IntList a;")

        def spec(self):
            data=super().spec()
            events=data["inventory"]
            events[-2:]=events[-2:][::-1]
            return data

    client=EarlierSecond(old.shape,old.initial,old.delta)
    need(client.spec()==model and old.spec()!=model,"changed destruction order")
    return client


def helper_text():
    def fragment(name):
        return source(BASE+name+".lean")
    shape=source(CHAIN)
    segment=(cut(shape,"noncomputable section\n","/-- Reuse the physical layout")+
             cut(shape,"theorem moveHead (h :", "/-- Walk the decreasing pending list")+
             "end Theseus.Tests.ChainView\nend\n\n")
    cases=cut(fragment("AuxiliaryCases"),"namespace Theseus.Tests.AuxiliaryCases","theorem standard ")
    cases+="end Theseus.Tests.AuxiliaryCases\n\n"
    law=fragment("ChainCompareLaw").split("import AuxiliaryCases\n",1)[1]
    reverse=cut(fragment("AuxiliaryReverse"),"noncomputable section\n","theorem update ")
    reverse+="end Theseus.Tests.AuxiliaryReverse\nend\n\n"
    sect=fragment("AuxiliaryChecksum")
    middle=cut(sect,"noncomputable section\n","theorem replay (")
    middle+=cut(sect,"def piece ","theorem exactPiece")
    middle+="end Theseus.Tests.AuxiliaryChecksum\nend\n\n"
    links=fragment("ChainCompareCaller")
    install=cut(links,"noncomputable section\n","def Reverse :=")
    install+=cut(links,"/-- Convert the actual", "/-- Install the supplied")
    install+="open AuxiliaryChecksum (piece)\n\n"
    install+=cut(links,"theorem segment ","theorem restore ")
    install+="end Theseus.Tests.ChainCompare\nend\n\n"
    search="namespace Theseus.Tests.InferTurn\n\n"
    search+=cut(fragment("links/TurnAssisted"),"theorem helper :", "theorem applyHelper ")
    search+="end Theseus.Tests.InferTurn\n\n"
    text=segment+cases+law+reverse+middle+install+search
    need(text.count("  cpp_aux\n")==1 and "cpp_aux_lookup" in text and
         all(x not in text for x in ("implementation","program","example ","cpp_aux_replay")),
         "unexpected helper or client")
    return text


def link(model):
    z,=model["allowed"]
    return (uses(["Open",*SDK[2:7],SDK[-1]])+helper_text()+"""namespace Campaign
open Theseus Theseus.Tests Theseus.Logic Theseus.Framework.Automatic Theseus.Library.IntList
open Theseus.Tests.AuxiliaryChecksum Theseus.Tests.ChainView

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem discovered : ChainCompare.Law := InferTurn.helper

theorem operation : ChainCompare.Operation := ChainCompare.realize discovered

theorem body : Spec program concrete := by
  refine ⟨Applications.Nodes.construct header,?_,Applications.Nodes.destroy header⟩
  intro op
  cases op with
  | empty => exact Applications.Nodes.empty header
  | push x => exact Applications.Nodes.push header x
  | pop a g old => exact Applications.Nodes.pop header a g old
  | reverse => exact operation header
  | clear => exact Applications.Nodes.clear header

"""+f"""theorem linked : Complete program {z} := caller body

theorem verified : VerifiedMain program (· = {z}) (fun _ => False) := linked.verified

theorem safe : NormalResult program {z} := verified.normal

"""+"""open Iris Iris.BI
local bi (IProp CppGF)

theorem parts {γ : GName} {a b : Addr} {xs ys : List Node} :
    piece γ a (xs ++ ys) b =
      iprop(⌜shape.clear ys.reverse b⌝ ∗ piece γ a ys (shape.front xs.reverse b) ∗
        piece γ (shape.front xs.reverse b) xs b) :=
  ChainCompare.divide discovered
"""+reports(REPORTS["Link"][1])+"end Campaign\n")


def audit(old,client,z):
    extra=",``Applications.Lists.clear" if client.reuse else ""
    prior=old.inventory_proof().split("theorem disposal :")[0]
    need(prior.startswith("private def ordered :"),"missing order control")
    return (uses(["Link","Witness","Lean"])+"""namespace Campaign
open Lean Theseus Theseus.Tests Theseus.Logic Theseus.Logic.Indexed Theseus.Library.IntList
open Theseus.Tests.ChainView Theseus.Tests.AuxiliaryCases Theseus.Tests.AuxiliaryChecksum Iris Iris.BI
local bi (IProp CppGF)

theorem strict (γ : GName) (xs _ys : List Node) (b : Addr) :
    tickets γ (relink shape b [] xs) = tickets γ (shape.rows xs.reverse b) := by
  fail_if_success cpp_aux_lookup
  fail_if_success cpp_aux_limited 3 64
  fail_if_success cpp_aux_limited 24 1
  fail_if_success cpp_aux_replay 2
  fail_if_success
    have staleAtCut : tickets γ (relink shape b [] xs) =
        tickets γ (shape.rows xs.reverse .null) := by cpp_aux_replay 3
  fail_if_success
    have sibling : relink shape b [] xs = shape.rows _ys.reverse b := by cpp_aux
  exact discovered γ xs b

theorem wrongOrientation (x : Int) :
    relink shape .null (node ⟨4,x⟩ .null) [⟨1,x⟩] ≠
      node ⟨4,x⟩ .null ++ shape.rows ([⟨1,x⟩] : List Node).reverse .null := by
  intro wrong
  have firstKey := congrArg (fun xs => xs.head?.map (fun row => row.1.1)) wrong
  change some 1 = some 4 at firstKey
  contradiction

theorem noOverlap (γ : GName) (x : Node) (a b : Addr) : piece γ a [x,x] b ⊢ ⌜False⌝ := by
  rw [ChainCompare.segment discovered,Framework.Segments.Shape.segment]
  iintro ⟨-,H⟩
  ihave %sep := shape.children $$ H
  ipureintro
  have ids := shape.identities sep
  simp at ids

"""+f"""example : {client.projection()} := disposal

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {z} :=
  ⟨VerifiedMain.only verified, fun eq => eq.symm ▸ witness⟩

"""+client.controls()["aliased_output"]+client.controls()["wrong_result"]+"""
open Theseus.AllocationTrace
"""+prior.replace("private def ordered","private def priorOrder")+"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem staleWord : priorOrder (record program 2000 (initial program)) = false := by
  decide +kernel
"""+checks()+"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let old := [`Theseus.Library.IntList.Program,`Theseus.Library.IntList.Link,
    `Theseus.Library.IntList.Implementation,`Theseus.Library.IntList.Client,
    `Theseus.Applications.ChainCallerOpen,`Theseus.Applications.ChainCallerNative]
  importBarrier [`Open] (old ++ [`Link,`Witness,`Theseus.Library.IntList.Library,
    `Theseus.Applications.ChainAPI,`Theseus.Framework.AuxiliaryMode])
  importBarrier [`Link] (old ++ [`Witness])
  importBarrier [`Witness] [`Open,`Link,`Theseus.Applications.ChainAPI,
    `Theseus.Applications.ChainCallerRegister,`Theseus.Framework.AuxiliaryMode]
  let some (.thmInfo proof) := (← getEnv).checked.get.find? ``operation
    | throwError "missing generated operation"
  let op := proof.value.consumeMData.eta
  unless op.getAppFn.equal (mkConst ``ChainCompare.realize) && op.getAppNumArgs == 1 &&
      op.appArg!.consumeMData.eta.equal (mkConst ``discovered) do
    throwError "helper substitution"
  let some (.thmInfo main) := (← getEnv).checked.get.find? ``linked
    | throwError "missing generated consumer"
  let c := main.value.consumeMData
  unless c.getAppFn.equal (mkConst ``caller) && c.getAppNumArgs == 2 &&
      c.appArg!.consumeMData.eta.equal (mkConst ``body) do throwError "provider substitution"
  let denied := [`Theseus.Tests.ChainView.assemble,`Theseus.Tests.ChainView.recovered,
    `Theseus.Tests.ChainView.reverseDerived,`Theseus.Tests.AuxiliaryReverse.operation,
    `Theseus.Tests.AuxiliaryCases.generated,`Theseus.Applications.Nodes.reverse,
    `Theseus.Applications.Nodes.invoke,`Theseus.Applications.Nodes.implementation,
    `Theseus.Library.IntList.invoke_spec,`Theseus.Library.IntList.implementation,
    `Theseus.Library.IntList.Client,`Theseus.run,`Theseus.OutcomeOf,`Theseus.AllocationTrace.record,
    ``staleWord,``wrongOrientation,``strict,``witness,``disposal]
  audit "caller" [``caller] (denied ++ [``operation,``body,``discovered])
    [``program,``Applications.Lists.reverse,``Applications.Lists.pop,``Applications.Lists.push,
     ``Applications.Lists.discharge"""+extra+"""]
  audit "inferred equality" [``discovered] (denied ++ [``program,``caller,``body,``operation])
    [``InferTurn.helper,``List.rec,``AuxiliaryCases.relink.eq_2,``List.reverse_cons,
     ``Framework.Segments.Shape.rows_append,``List.append_assoc]
  audit "operation" [``operation] (denied ++ [``program,``body,``caller,``parts])
    [``discovered,``ChainCompare.realize,``ChainCompare.update,``AuxiliaryReverse.accumulate,
     ``AuxiliaryReverse.next,``ChainView.turn,``ChainView.finish,``Applications.Nodes.reversePath]
  audit "public answer" [``verified] denied [``header,``caller,``body,``operation,``discovered,``linked]
  audit "reversible cut" [``parts] (denied ++ [``operation,``program,``body,``verified])
    [``ChainCompare.divide,``ChainCompare.segment,``discovered,
     ``Framework.Segments.Shape.split,``Framework.Segments.Shape.append]
  audit "witness" [``witness,``disposal] [``caller,``body,``VerifiedMain,``Theseus.Logic.wp,``discovered]
    [``program,``Library.Execution.completed,``AllocationTrace.record_sound]
  audit "result" [``exactResult] [``staleWord] [``verified,``witness]
"""+reports(REPORTS["Checks"][1])+"end Campaign\n")


def prefix(role,text,out):
    """Match the reviewed reverse search transcript up to layout and heartbeat count."""
    if role!="Link":
        return ""
    head,mark,_=out.partition("'Campaign.header'")
    need(mark and head.endswith("\n") and not re.search("warning:|error:|panic|sorry",head),
         "unknown synthesis diagnostic")
    summary,sep,hb=" ".join(head.split()).rpartition(" raw heartbeats ")
    need(sep and re.fullmatch("[1-9][0-9]{0,9}",hb) and int(hb)<=2_000_000_000,
         "unknown synthesis limit")
    need(summary.startswith("auxiliary discovery 3 congruence=1 ") and
         sha256(summary.encode()).hexdigest()==STAMP,"changed search evidence")
    return head


def generate(value):
    lib=library()
    case=lib.campaign.Case(FAMILY,*domain(value))
    model=oracle(value)
    old=case.library()
    client=swapped(old,model)
    z,=model["allowed"]
    roles=dict(Open=views.caller(z),Link=link(model),Witness=views.witness(client,z),Checks=audit(old,client,z))
    need(list(roles)==list(ORDER)[1:],"synthesis role order")
    for name,text in roles.items():
        if name!="Checks":
            lib.campaign.screen(text)
        need(re.findall(r"^#print axioms (\S+)$",text,re.M)==REPORTS[name][1],"synthesis reports")
    return lib.asdict(case),client.source(),roles
