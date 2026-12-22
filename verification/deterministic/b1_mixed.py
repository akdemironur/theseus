"""Tagged interleaved ownership. Keep open proofs before the private providers."""
from pathlib import Path
import json

import b1_projection as b
from b1_projection import BASE, ROOT, need, same
from b1_projected_laws import Reviewed, PARTS, add, chunk, unique, prints, flatten, read

SELF=BASE+"b1_mixed.py"
VIEW="tests/framework/views/"
CLIENT="tests/framework/clients/"
PAIR=[BASE+"packages/"+p+".json" for p in ("A","B","Both")]
INPUT,LINK,OUT,AUDIT="MixedInput MixedInstall MixedObserve MixedReview".split()
T="Theseus.Tests."
A="Theseus.Framework.Automatic."
L=T+"PairedList."
P="Combined.Paired."
I="Combined.Install."
W="Combined.Reachable."
N="Combined.Native."
ORDERS=["AB","BA"]
PINS = {
    "examples/deterministic/alternative/accumulator.hpp":"24acafc510bf09552f914ab5a4f9b79a178a0f4415a0ac10a26790e184943cf3",
    "examples/deterministic/step.cpp":"4d29c7bc75a0df4311cb3ccb6498a2b50bbf505ec2411da14acba5807b6a1914",
    "examples/deterministic/refuse.cpp":"a7a0cb6a431e390bf0e2cdc9bc09ffcad00f6a2c4f5af00c3e1e20e7831abb19",
    "Theseus/Framework/Automatic/Mode.lean": "f52f4cb9cf10defc330345132d19bddffd9d1a5bfa5947349d50ea690caf7ffc",
    "Theseus/Framework/Automatic/Together.lean": "ee22478c6a89c703bf3dfd5af22caed9db2ab4843856cd3d4320df0ce2ea0384",
    "Theseus/Framework/MixedTable.lean": "b28819c5d90ee5af6c066a6644043ed61e2da0a0c3fa8d14fabe8c1636c80698",
    "examples/deterministic/a/accumulator.hpp": "e81b2bb3a99f80898b6f981c96824d67d69d5b07a38fdfb93f49e804f58bba0a",
    "examples/deterministic/ab/both.hpp": "1177f5e6b2c1b4644558f27793b9aefa05bebac928250d38b561b84fd114b2c1",
    "examples/deterministic/accumulation.hpp": "0ae56f1254d34e164125ab8d781bc2d2a50c9096cdfaac0492dbd74fb82acd16",
    "examples/deterministic/b/owner.hpp": "78a1ebd09602199dc6b2c5045993884c38623f592044f63d5ad471b573574ad6",
    "examples/deterministic/ba/both.hpp": "9d0c9a4d260231fa31256b30b2f8aa5485be5243b819e580d13d81d0d20b19f6",
    "examples/deterministic/combined.cpp": "67347c0d966d4777a95234da2910104371a3444174ed1a6b134c27fa5530946a",
    "examples/deterministic/count.hpp": "1bafdb711a10434beba9c9e5ef3e3853578c100736223d62bb5015b7be8f71e9",
    "examples/deterministic/recover.cpp": "ef6d103ff069c16211d681d0aac5af29bca54e6a17e86315195c23dd33d37823",
    "examples/deterministic/transfer.cpp": "5b6dafbe92a2d329966f4e47a87c8fa631e2766bb62090aed9264d723278c300",
    "examples/library/int_list.hpp": "8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "examples/library/unique_int.hpp": "80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "tests/framework/clients/CombinedBindings.lean": "0cef996d892217fa6fe928b81cbc0de856e1cb719ff3d64bb1a83f8a51465d4e",
    "tests/framework/clients/CombinedClient.lean": "37f1e3bdcb630c02ee76ed903b32a357621ce158098541ad390ce97fc1461b6f",
    "tests/framework/clients/CombinedLinks.lean": "d6c646c203d04fe39bf38c56b44164422c73ae4025ef52e21ea8e30522e879d0",
    "tests/framework/clients/CombinedOpen.lean": "845b18d05fabfd44e6dfe03c3ee57b5e1087763874889feb001ab6805e990cdd",
    "tests/framework/clients/CombinedRealization.lean": "6f23b322dcbc15c2b3e872d0fbd5a5bcc2b1d7349e356387553e19deb6e903ac",
    "tests/framework/clients/CombinedResults.lean": "cf01341514fb056d53d921079d5a08a7649b0030d412e9ea82527a93c8c18a06",
    "tests/framework/clients/CombinedWitness.lean": "13abbcdc42d6247c654f22310a78f984dd1941f0d206676313f501878c4a64e1",
    "tests/framework/views/MixedLink.lean": "9af536d0de69a0d88b9349d3f662f6b3a6950ad2484421105480df54366f53cb",
    "tests/framework/views/MixedList.lean": "59952cf36b42dfbd3c537662b8e9724b7592d56b44b8d8a0ef340cd42ae96e74",
    "tests/framework/views/MixedWitness.lean": "0a6e848ffa00e47b12f91868cab77fbc65a21c721e41e21b78552e54e8f909fa",
    "tests/framework/views/mixed_list.cpp": "6252fa88c30319b088ea79ab59ea173089b2d0ae7ab4942cba17d7b5e4b43e8f",
    "tests/framework/views/mixed_list.hpp": "62357b76929ec9747068fabfee754fa293583161df888e8aaa519cfc39fc7af3",
    "verification/deterministic/b1_projected_laws.py": "c38e12147a330f42717275e3d2c6fb6da4a0612fdb9d58e78a6ef83a1286de30",
    "verification/deterministic/packages/A.json": "78e785ea56d262840c70405045988746acbb067c673747341d539f61777725aa",
    "verification/deterministic/packages/B.json": "d4b7a598ab34c129b6db7c7a7e3635fac32651f4a12e5f5c35b795677b1b61be",
    "verification/deterministic/packages/Both.json": "fac3065630b95d0812be532af5e1e09ef07b78459bc70545439a73dca9d049b4",
    "verification/deterministic/pair/generate.py": "9662245b77cf4ef7df01a8d2ed70854e3ef10e3da05d10a77bd0e5a6f85d15e5"
}


def client(mod):
    return read(PINS,CLIENT+"Combined"+mod+".lean")


def pair_inputs(graph,native):
    # Reconcile the public translation recipes, then include only imports
    # reachable from the two concrete clients or the corresponding checks.
    flat={}
    units=b.n.phases.generate
    for filename in PAIR:
        data=json.loads(read(PINS,filename))
        for part in data["parts"]:
            for m in part["modules"]:
                same(flat.setdefault(m,part["root"]),part["root"],"flat module")
        for spec in data["translations"]:
            name=spec["mod"]
            unit=units.UNITS[name]
            same(spec,dict(mod=name,decl=unit.name,includes=[str(units.SRC/r) for r in unit.roots],
                           headers=[str(units.SRC/f) for f in unit.headers],
                           client=str(units.SRC/unit.client) if unit.client else ""),"pair translation")
            need(name not in flat and name not in native,"duplicate unit")
            native[name]=dict(definition=unit.name,files=unit.sources(),
                              flags=unit.command(Path(name+".lean"))[6:])

    def visit(m):
        if m in graph or m.partition(".")[0] in b.catalog.EXTERNAL:
            return
        if m in native:
            base,path,imports="@translations",m+".lean",["Theseus.Declarations"]
        elif m in flat:
            base=flat[m]
            path=str(Path(base)/(m+".lean"))
            imports=b.catalog.imports(m,path)
        else:
            need(m.startswith(("Theseus.","tests.framework.")),"missing support "+m)
            base,path=b.catalog.source(m)
            imports=b.catalog.imports(m,path)
        graph[m]=dict(base=base,path=path,imports=imports,compile=not m.startswith("Theseus."))
        for child in imports:
            visit(child)

    visit("CombinedResults")


def list_input(manual):
    src=read(PINS,VIEW+"MixedList.lean")
    setup=chunk(src,"import MixedSource","/-!")+chunk(src,"noncomputable section","theorem client ")
    setup=unique(setup,"namespace "+T+"MixedList","namespace "+L[:-1])
    declaration=chunk(src,"theorem client ","  cpp_client")
    steps="  cpp_client\n"
    if manual:
        steps="""  apply Run.normal both.provider.ledger
  case entry => rfl
"""
        for tag,law in (("inl","start"),("inr","acquire"),("inl","start")):
            steps+=f"""  apply Run.step
  case line =>
    apply Table.Introduction.liftWith (h := Table.Inclusion.{tag} (Class.table V) (Class.table W))
    case' op => apply Class.DefaultCtor.start {law}
    all_goals first | rfl | exact of_decide_eq_true rfl
"""
        steps+="""  apply Run.step
  case line =>
    apply Command.discard
    apply Table.Operation.liftWith (h := Table.Inclusion.inl (Class.table V) (Class.table W))
    case' op => apply Class.IntCall.invoke push
    case' cut => cpp_edit_slot
    all_goals first | rfl | exact of_decide_eq_true rfl | (unfold Logic.Fits; exact of_decide_eq_true rfl)
  cpp_automatic_run
"""
    return dict(setup=setup,target=declaration,operations=steps,close="\nend "+L[:-1]+"\n")


LIST_LINK="""import MixedInput
import MixedLink

namespace Theseus.Tests.PairedList
open Logic Framework Framework.Automatic Applications.Mixed MixedSource

theorem complete : Complete program 42 := by
  obtain ⟨storage,start,change,test⟩ := Chains.laws (Applications.Nodes.implementation MixedLink.chain)
  obtain ⟨drop,acquire,look⟩ := MixedLink.owner
  exact client ⟨storage.destroy,drop⟩ start acquire change test look

theorem safe : NormalResult program 42 := complete.verified.normal

end Theseus.Tests.PairedList
"""


def list_review():
    src=read(PINS,VIEW+"MixedList.lean")
    controls=chunk(src,"theorem client ","  cpp_client")
    controls=unique(controls,"theorem client (both :","theorem twoAmbient (both _duplicate :")
    return """import MixedInstall
import MixedWitness

namespace Theseus.Tests.PairedList
open Logic Framework.Automatic Applications.Mixed MixedSource

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨complete.verified.only, fun h => h.symm ▸ MixedLink.reachable⟩

variable {V : Class.Realization Chains.shape} {W : Class.Realization Owner.shape}
"""+controls+"""  fail_if_success cpp_automatic_start
  clear _duplicate
  cpp_automatic_start
  cpp_automatic_run

end Theseus.Tests.PairedList
"""


LEDGER="""
inductive Tag
  | ambient | sender | receiver | asset

def Live (m : Memory) (i : Nat) := ∃ blk, m.blocks[i]? = some (some blk)

def owns (m : Memory) (i : Nat) : Tag → Prop
  | .ambient => i < m.blocks.size ∧ Live m i
  | .sender => (src m).ownsBlock i
  | .receiver => (dst m).ownsBlock i
  | .asset => i = m.blocks.size + 1

theorem exclusive {i : Nat} {a b : Tag} (left : owns m i a) (right : owns m i b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (simp only [owns,src,dst,Unique.Site.ownsBlock] at left right; omega)

theorem cover (start : Started b W m opened) (i : Nat) (live : Live opened i) :
    ∃ t, owns m i t ∧ ∀ u, owns m i u → u = t := by
  suffices h : ∃ t, owns m i t by
    obtain ⟨t,proof⟩ := h
    exact ⟨t,proof,fun _ hu => exclusive hu proof⟩
  obtain ⟨blk,atSlot⟩ := live
  by_cases old : i < m.blocks.size
  · exact ⟨.ambient,old,blk,(start.prior i old).symm.trans atSlot⟩
  by_cases s : (src m).ownsBlock i
  · exact ⟨.sender,s⟩
  by_cases d : (dst m).ownsBlock i
  · exact ⟨.receiver,d⟩
  by_cases j : i = m.blocks.size+1
  · exact ⟨.asset,j⟩
  have dead := start.retired i (by omega) (Array.getElem?_eq_some_iff.mp atSlot).choose s d j
  rw [dead] at atSlot
  cases atSlot

theorem untouched (start : Started b W m opened) (zero : m.blocks[0]? = some none) :
    opened.blocks[0]? = some none := by
  have old : 0 < m.blocks.size := (Array.getElem?_eq_some_iff.mp zero).choose
  have bound : 0 < opened.blocks.size := by rw [start.size]; omega
  obtain ⟨value,here⟩ : ∃ value, opened.blocks[0]? = some value :=
    ⟨_,Array.getElem?_eq_getElem bound⟩
  cases value with
  | none => exact here
  | some blk =>
    obtain ⟨tag,owned,_⟩ := cover start 0 ⟨blk,here⟩
    have absent : ¬Live m 0 := by simp [Live,zero]
    cases tag <;> simp only [owns,src,dst,Unique.Site.ownsBlock] at owned
    · exact (absent owned.2).elim
    all_goals omega

theorem remaining (change : Changes m out 12 (fun _ => False)) (i : Nat) :
    Live out i ↔ Live m i := by
  by_cases old : i < m.blocks.size
  · simp only [Live,change.same i old (fun bad => bad)]
  constructor
  · rintro ⟨blk,h⟩
    rw [change.retired i (by omega) (Array.getElem?_eq_some_iff.mp h).choose] at h
    cases h
  · rintro ⟨blk,h⟩
    exact (old (Array.getElem?_eq_some_iff.mp h).choose).elim

/-- Reconstruct the dead-slot component at the actual scope exit by
    excluding a newly live block. Every other field is retained. -/
theorem rejoin (unchanged : ∀ i, Live out i ↔ Live m i)
    (size : out.blocks.size = m.blocks.size + 12) (i : Nat) (prev : m.blocks[i]? = some none) :
    out.blocks[i]? = some none := by
  have bound : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp prev).choose
  have lt : i < out.blocks.size := by rw [size]; omega
  obtain ⟨v,atSlot⟩ : ∃ v, out.blocks[i]? = some v := ⟨_,Array.getElem?_eq_getElem lt⟩
  cases v with
  | none => exact atSlot
  | some blk =>
    obtain ⟨old,h⟩ := (unchanged i).mp ⟨blk,atSlot⟩
    rw [prev] at h
    cases h

"""


BUNDLE="""
structure Provider {S : Type} (p : Program) (a : Names) (b : Owner.Names) (ctor : String)
    (V : Accumulator.View S) (W : Owner.View) (life : Lifetime p a V total 4) : Prop where
  counter : Accumulator.Spec p a.advance a.get V
  stable : Stable V
  vacant : life.installed.blocks[0]? = some none
  runtime : life.installed.constantFloor = none
  owner : Owner.Client.Ops p b W
  active : Owner.Client.Active W
  destroy : Owner.Destroy p b.destroy W
  declare : Declare p b ctor W

"""


def pair_input(manual):
    raw=client("Open")
    start=("import CombinedOpen\n\nnoncomputable section\nnamespace "+P[:-1]+"\n"+
           chunk(raw,"open Theseus ","def writes ")+chunk(raw,"private theorem separate ","private theorem prior "))
    nested=chunk(raw,"theorem nested ","def history ")
    nested=unique(nested,"have untouched := (start.prior _ (Array.getElem?_eq_some_iff.mp zero).choose).trans zero",
                  "have untouched := Paired.untouched start zero")
    methods=chunk(raw,"theorem cross ","def Entry ")
    methods=unique(methods,"  obtain ⟨rfl,rfl,same⟩ := facts","  obtain ⟨rfl,rfl,earlier⟩ := facts\n  have same := {earlier with dead := rejoin (remaining earlier) earlier.size}")
    proof=chunk(raw,"theorem verify ","#print axioms restore")
    # Explicit and packaged routes use the same body, order, frames and exact post.
    if not manual:
        args=chunk(methods,"theorem cross ","    (support :")
        args=args.removeprefix("theorem cross ")
        same(methods.count(args),2,"same package arguments")
        methods=methods.replace(args,"{life : Lifetime p a V total 4} (ops : Provider p a b ctor V W life)\n")
        methods=unique(methods,"owner active destroy declare (advance.dead _ zero) (advance.runtime runtime)",
                       "ops.owner ops.active ops.destroy ops.declare (advance.dead _ ops.vacant) (advance.runtime ops.runtime)")
        methods=unique(methods,"observe ops life (stable support same)",
                       "observe ops.counter life (ops.stable support same)")
        methods=unique(methods,"(ops.advance γ","(ops.counter.advance γ")
        methods=unique(methods,"cross ops life stable zero runtime owner active destroy declare","cross ops")
        proof=unique(proof,"  intro γ post finish","  intro γ post finish\n  let provider : Provider p a b ctor V W life :=\n    ⟨ops,stable,zero,runtime,owner,active,destroy,declare⟩")
        proof=unique(proof,"advance ops life stable zero runtime owner active destroy declare finish","advance provider finish")
    return dict(setup=start,taggedCover=LEDGER,nested=nested,bundle="" if manual else BUNDLE,
                consume=methods,client=proof,close="end "+P[:-1]+"\n")


def pair_link():
    binds=chunk(client("Links"),"theorem clientAB :","#print axioms abRoot")
    for order in ORDERS:
        binds=unique(binds,"verify "+order.lower()+"Checked.initialState",
                     "Paired.verify "+order.lower()+"Checked.initialState")
    calls=chunk(client("Realization"),"theorem completeAB ","#print axioms completeAB")
    calls=calls.replace("Native.client","Paired.client")
    return """import MixedInput
import CombinedLinks
import CombinedTotal
import CombinedDeclare
import OwnerSafety

namespace Combined.Paired
open Theseus Theseus.Logic Theseus.RollbackTrace Combined.Native Combined.Install

"""+binds+calls+"end "+P[:-1]+"\n"


PAIR_REJECT="""
variable {b : Owner.Names} {W : Owner.View} {m opened : Memory}

theorem twoAmbient (start : Started b W m opened) (active : Owner.Client.Active W) :
    ¬ ((∀ i, Live opened i → owns m i .ambient) ∧
        (∀ i, Live opened i → owns m i .sender ∨ owns m i .receiver ∨ owns m i .asset)) := by
  intro bad
  obtain ⟨blk,present,_⟩ := active.root start.full
  have old := bad.1 _ ⟨blk,present⟩
  rcases bad.2 _ ⟨blk,present⟩ with h|h|h <;> have eq := exclusive old h <;> contradiction

theorem wrongTag : ¬owns m (dst m).root .sender := by
  intro wrong
  have eq := exclusive wrong (show owns m (dst m).root .receiver from Or.inl rfl)
  contradiction

theorem lostOwner (start : Started b W m opened) (active : Owner.Client.Active W) :
    ¬ (∀ i, Live opened i → owns m i .ambient ∨ owns m i .sender ∨ owns m i .asset) := by
  intro bad
  obtain ⟨blk,present,_⟩ := active.root start.empty
  have right : owns m (dst m).root .receiver := Or.inl rfl
  rcases bad _ ⟨blk,present⟩ with h|h|h <;> have eq := exclusive h right <;> contradiction
"""


def pair_review():
    outcomes=chunk(client("Results"),"theorem exactAB ","theorem rejectOld ")
    return """import MixedInstall
import CombinedWitness
import CombinedResults

namespace Combined.Paired
open Theseus Theseus.Logic Theseus.RollbackTrace

"""+outcomes+PAIR_REJECT+"\nend "+P[:-1]+"\n"


def pair_evidence(manual):
    hidden=["Combined.Install","Combined.Native","Combined.Reachable","Owner.Provider","Owner.Move",
            "Owner.Install","Owner.Native","Accumulator.concrete","Accumulator.advance","Transported",
            "ShiftTest","Pair","Theseus.Library.Execution","Theseus.RollbackTrace.record"]
    old=["Combined.verify","Combined.cross","Combined.advance","Combined.nested"]
    support=[P+x for x in ("advance","cross","nested","untouched","cover","exclusive","rejoin","remaining")]
    support+=["Combined.observe","Combined.cleanup","Combined.restore","Owner.Client.send",
              "Owner.Client.Ops.send","Owner.Client.Laws.frame","Owner.Destroy","Accumulator.Spec.advance",
              "Accumulator.Spec.get","Accumulator.Client.Lifetime.leave","Accumulator.Client.Lifetime.declare"]
    if not manual:
        support+=[P+"Provider."+x for x in ("counter","owner","active","stable","destroy","declare")]
    checks=[(P+"verify",old+hidden,support)]
    types=[(P+"verify","Combined.verify")]
    previous=[]
    for order in ORDERS:
        body="Pair.client"+order
        other="Pair.client"+("BA" if order=="AB" else "AB")
        client=P+"client"+order
        previous+=[N+"client"+order,I+"complete"+order,I+"safe"+order,I+"verified"+order,I+"trace"+order]
        checks.append((client,old+[N+"client"+order,other,"Combined.Install","Owner.Provider",W[:-1]],
                        [P+"verify",N+"Checked.initialState",body]))
        for label in ("safe","trace"):
            needed=[client,body,I+"spec"+order,I+"destroy"+order,I+"declare"+order,
                    I+"life"+order,"Owner.Native.combined"+order,"Owner.Move.transferRule",
                    "Theseus.Logic.Indexed.issue_checked"]
            if label=="safe":
                needed+=[P+"verified"+order,"Theseus.Logic.VerifiedMain.normal","Theseus.Logic.adequacy"]
            else:
                needed+=["Owner.Client.Complete.observes"]
            checks.append((P+label+order,old+previous+[other,W[:-1],"Theseus.Library.Execution.witness"],needed))
        checks+=[
            (W+"walk"+order,[P[:-1],"Combined.Install",other],["Theseus.RollbackTrace.record_sound",body]),
            (W+"storage"+order,[P[:-1],"Combined.Install",other],["Theseus.AllocationTrace.record_sound",body]),
            (P+"exact"+order,[other,"Combined.exact"+order],[P+"verified"+order,W+"walk"+order]),
            (P+"walk"+order+"_iff",[other,"Combined.walk"+order+"_iff"],[P+"trace"+order,W+"walk"+order])]
        types.append((client,N+"client"+order))
        for part in ("complete","verified","safe","trace"):
            types.append((P+part+order,I+part+order))
    checks.append((P+"sameWalk",["Combined.sameWalk"],[P+"walkAB_iff",P+"walkBA_iff"]))
    types.append((P+"sameWalk","Combined.sameWalk"))
    # Exercise the same exclusion mechanism against a real dependency in the installed proof.
    checks.insert(0,(P+"safeAB",old,[I+"specAB"]))
    groups=[([INPUT],old+hidden,[P+"verify",P+"remaining"]),
            ([LINK],old+previous+[W[:-1]],[P+"safeAB",P+"safeBA",P+"traceAB",P+"traceBA"]),
            ([OUT],["Combined.sameWalk"],[P+"sameWalk",P+"lostOwner",P+"wrongTag",P+"twoAmbient"])]
    return checks,types,groups


def list_evidence():
    ban=[T+"MixedLink",T+"MixedWitness","Theseus.Applications.Nodes","Theseus.Applications.Owner",
         T+"MixedSource.header","Theseus.Library.Execution.witness","Theseus.RollbackTrace.record"]
    old=[T+"MixedList.client",T+"MixedLink.complete",T+"MixedLink.safe",T+"MixedLink.exactResult"]
    calls=[A+x for x in ["Together.provider","Together.destroy","Table.Destructor.sum","Table.Destructor.all",
         "Table.Inclusion.inl","Table.Inclusion.inr","Class.DefaultCtor","Class.Query","Class.IntCall","Run.normal"]]
    m=T+"MixedList."
    links=[T+"MixedLink."+x for x in ("aggregate","chain","construct","observe","destroy","shift")]
    checks=[(L+"safe",old,[T+"MixedLink.owner"]),
            (L+"client",old+ban,[T+"MixedSource.program",*calls]),
            (m+"live",ban,[A+"MixedTable.coverage",A+"MixedTable.disjoint"]),
            (m+"cleanup",ban,[A+"MixedTable.remaining",A+"Remaining.empty"]),
            (L+"safe",old+[T+"MixedLink.reachable",T+"MixedWitness","Theseus.Library.Execution.witness"],
             [L+"client",*links,"Theseus.Applications.Nodes.implementation",
              A+"Complete.verified","Theseus.Logic.VerifiedMain.normal"]),
            (T+"MixedWitness.trace",[L[:-1],T+"MixedLink",T+"MixedList"],
             [T+"MixedSource.program","Theseus.RollbackTrace.record_sound"]),
            (T+"MixedWitness.released",[L[:-1],T+"MixedLink",T+"MixedList"],
             [T+"MixedSource.program","Theseus.AllocationTrace.record_sound"]),
            (L+"exactResult",old,[L+"complete",T+"MixedLink.reachable","Theseus.Logic.VerifiedMain.only"])]
    types=[(L+"client",m+"client")]+[(L+x,T+"MixedLink."+x) for x in ("complete","safe","exactResult")]
    return checks,types,[([INPUT],old+ban,[L+"client",*calls]),([LINK],old,[L+"safe",L+"client"]),
                         ([OUT],old,[L+"twoAmbient",L+"exactResult"])]


class Mixed(Reviewed):
    ROW,INPUT_MODE,SELF = "mixed","contract-only",SELF
    POLICY="cc5381cc3720fa279b6b97936cef72f92266287e6bd90c2ad183cc558346262a"
    SITES,ARMS=["combined","mixed-list"],["explicit","public"]
    MEASURED,AUDIT,PINS,EMBEDDED=INPUT,AUDIT,PINS,{}

    def support(self):
        graph,native=b.support("mixed")
        add(graph,PARTS,True)
        pair,units={},{}
        pair_inputs(pair,units)
        add(pair,PARTS,True)
        return {"mixed-list":(graph,native),"combined":(pair,units)}

    def design(self,folder,slot,deps):
        return super().design(folder,slot,deps[slot["case"]])

    def archives(self,site):
        if site=="mixed-list":
            return {VIEW+"MixedList.lean",VIEW+"MixedLink.lean"}
        return {CLIENT+"Combined"+f+".lean" for f in ("Open","Links","Results","Realization")}

    def inputs(self,case,slot,texts):
        read(PINS,BASE+"b1_projected_laws.py")
        files=super().inputs(case,slot,texts)
        if slot["case"]=="combined":
            read(PINS,BASE+"pair/generate.py")
            files.update([*PAIR,BASE+"pair/generate.py"])
        return files

    def boundary(self,case,site,arm):
        prefix=b.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(prefix["order"])],prefix["order"],"open before private")
        names=set(prefix["graph"])
        need(names.isdisjoint({"MixedLink","MixedHeader","MixedWitness","MixedList","CombinedWitness",
            "CombinedTotal","CombinedLinks","CombinedResults","CombinedRealization","CombinedMethods",
            "OwnerInstall","OwnerProvider","OwnerComplete","AccumulatorMethods","AccumulatorLink",
            "Theseus.Applications.Nodes","Theseus.Applications.Owner",LINK,OUT}),"provider leaked")
        if site=="mixed-list":
            same(sorted(prefix["native"]),["MixedSource"],"list public input")
            same(sorted(case["native"]),["MixedHeader","MixedSource"],"list translations")
        else:
            need(not prefix["native"] and "CombinedOpen" in names,"combined caller input")
            same(sorted(case["native"]),sorted(b.n.phases.generate.UNITS),"pair translations")

    def endpoints(self,slot):
        if slot["case"]=="combined":
            public=[P+"Provider.counter",P+"Provider.owner"] if slot["arm"]=="public" else []
            return dict(provider=[P+"cover",P+"remaining",P+"nested",*public],
                        client=[P+"verify",P+"clientAB",P+"clientBA"],
                        link=[P+"completeAB",P+"completeBA"],
                        adequacy=[P+"safeAB",P+"safeBA",P+"exactAB",P+"exactBA",P+"sameWalk"],
                        witness=[W+n+o for o in ORDERS for n in ("walk","storage")])
        return dict(provider=[A+"Together.destroy",T+"MixedList.live",T+"MixedList.cleanup"],
                    client=[L+"client"],link=[L+"complete"],adequacy=[L+"safe",L+"exactResult"],
                    witness=[T+"MixedWitness.trace",T+"MixedWitness.released",T+"MixedLink.reachable"])

    def controls(self,slot):
        pair=slot["case"]=="combined"
        ctx=P if pair else L
        sides=P if pair else T+"MixedList."
        return {"proof:two-ambient-covers":[ctx+"twoAmbient"],"proof:wrong-tag":[sides+"wrongTag"],
                "proof:lost-owner":[sides+"lostOwner"],"audit:provider-leak":[ctx+("verify" if pair else "client"),ctx+("safeAB" if pair else "safe")]}

    def sections(self,site,arm):
        need(site in self.SITES and arm in self.ARMS,"unsupported mixed comparison")
        return (pair_input if site=="combined" else list_input)(arm=="explicit")

    def body(self,site,arm):
        pair=site=="combined"
        slot=dict(case=site,arm=arm)
        names=list(dict.fromkeys(flatten(self.endpoints(slot))+flatten(self.controls(slot))))
        return {INPUT:"".join(self.sections(site,arm).values()),
                LINK:pair_link() if pair else LIST_LINK,
                OUT:(pair_review() if pair else list_review())+prints(names)}

    def evidence(self,site,arm):
        return pair_evidence(arm=="explicit") if site=="combined" else list_evidence()


assign=Mixed()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
