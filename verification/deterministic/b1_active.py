"""Two measured cleanup boundaries with a separately linked result and typed controls."""
import b1_projection as b
from b1_projected_laws import Reviewed, PARTS, add, unique, chunk, read, prints, flatten
from b1_projection import BASE, need, same

SELF=BASE+"b1_active.py"
INPUT,LINK,OUT,CHECK="ActiveInput ActiveResult ActiveObserve ActiveReview".split()
G="GrowthReplay."
M="Theseus.Library.Mini."
F="Composition.ActiveCut."
LC="Theseus.Framework.LifetimeComposition."
A=G+"LiveCall."
B=F+"LiveCall."
DIR="tests/framework/lifetime/"
BODY="Theseus.Library.Recovery.Body"
DTR="Theseus/Library/Mini/Destruction.lean"
PINS={
    "Theseus/Framework/LifetimeComposition.lean": "6f9eb8deecae5bafff9e2299cd720d7c2f82c06a94b6d366618ff3a93eda6519",
    "Theseus/Framework/LifetimeGrowth.lean": "c2fabfd288fae60e692943c7d3486c318ed37ef6095446dc16e98e372f4297c2",
    "Theseus/Library/Mini/Destruction.lean": "41a99c613b6f7b23ec609ca32f756840f3cbada5dc7d5ece6857570a9c6fc5b5",
    "Theseus/Library/Mini/Discard.lean": "441150d57c3b19b169c8e2029ba34caa4947c438c764d815580b2ec6433e50c6",
    "Theseus/Inputs/Mini.lean": "fd2d046816f76333b6af4f4cb9526710ec4430ccf8831df0599edc6050f72ffd",
    "Theseus/Library/Mini/Library.lean": "13af97f556f4fbca4a2d398cd9ce9fb188407881bc9486ff18c84fecbc4a1587",
    "Theseus/Library/Mini/Program.lean": "fd29971e8adfccd69d2023336c077f9fea8a6e8ef7f6728483a47d2787f21615",
    "Theseus/Library/Mini/Witness.lean": "5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "Theseus/Library/Recovery/Body.lean": "e41c678849e954fe34329264370a6e7d3eee892d0e6d64d3f3e96e0df6f5fb24",
    "examples/library/body_failure.cpp": "fa5154f445981f0ea86e85156220f24566b4f0173f6fea3f4ee7b1348139d998",
    "examples/library/mini_vector.hpp": "6bdb9700f7ca5760cf7d9afcd153eac5f727047cc94675fa39fa048997fac82b",
    "examples/library/vector.cpp": "4afaa6b6a1f7b351c3bccb99019ccb0b5a30a36d446f56acac49b422ccad61a5",
    "tests/framework/lifetime/ActiveCut.lean": "b1db260590a20f962c034a6ef21f67f99c62cf054873dc3ffb9f14c0cc94f9c3",
    "tests/framework/lifetime/ActiveCutControls.lean": "54cd7c3397355297500e20c57af5743544b899d8d93955fed72f74d36d96e249",
    "tests/framework/lifetime/ActiveCutEnd.lean": "524e130f9fbf1613fbd855b7c214d003bdd44c3ec35d23af056e04bfca5040d1",
    "tests/framework/lifetime/ActiveCutResume.lean": "a81cd431c19301547382f5050ef103f45e18d5dc5086f488f098b2e8f48ff6c6",
    "tests/framework/lifetime/ActiveFrameMain.lean": "92ca8774a76194117c621782996f1198ddecb94890d054892294c02993c925ad",
    "tests/framework/lifetime/CompositionMode.lean": "5fb599e58765f0485daf60a3efe96db1af92ca976aa9147f731438f65732c2c9",
    "tests/framework/lifetime/GrowthActive.lean": "44b880fae7ffda233b472fed6b1d063f2fcf7e0a791cf3339bec0ff820538af7",
    "tests/framework/lifetime/GrowthPrefix.lean": "2b4e2cb30d9c7ffdcb540c41c9069c085c2316262391b4a681e548ad2903ff28",
    "tests/framework/lifetime/InteractionCleanup.lean": "8463b405adc092fd27737a169be063dade2c1820c7769978cc90d52523f0efff",
    "tests/framework/lifetime/InteractionCleanupRun.lean": "084c6b4a5910ec4d36e11d3c386ec47d3bbff0b952dc3bf92d339dbf5e145e43",
    "tests/framework/lifetime/InteractionClient.lean": "cf4afc69beef610d28128d8edcd7b44f66df0c8e4d17d884ba35d8446376f4cd",
    "tests/framework/lifetime/InteractionLink.lean": "ca3b03c329c94a30e3c66568d993141a890a856bb8b67956fa4fea3afb3747a2",
    "verification/deterministic/b1_projected_laws.py": "c38e12147a330f42717275e3d2c6fb6da4a0612fdb9d58e78a6ef83a1286de30"
}


def source(mod):
    return read(PINS,DIR+mod+".lean")


def growth(cuts):
    src=source("GrowthActive")
    setup="import GrowthActive\n\n"+chunk(src,"noncomputable section","def freeSlots ")
    setup=unique(setup,"namespace GrowthReplay\n","namespace GrowthReplay.LiveCall\n")
    law=chunk(src,"theorem enter ","theorem retire ")
    law=unique(law,"theorem enter ","theorem current ")
    # Preserve the exact endpoint, ticket outputs and old word in both arms.
    end=chunk(src,"theorem retire ","#print axioms")
    end=unique(end,"theorem retire ","theorem finish ")
    end=unique(end,"entry := enter ","entry := current ")
    end=unique(end,"charged⟩ := suffix ","charged⟩ := work ")
    partition=""
    if cuts:
        partition=chunk(src,"theorem beforeFree ","theorem AtFree.releaseTable")
        partition=unique(partition,"theorem beforeFree ","theorem emptyTable ")
        body=chunk(src,"theorem suffix ","def request ")
        body=unique(body,"beforeFree (vs","emptyTable (vs")
        body=unique(body,"theorem suffix ","theorem work ")
    else:
        # Inline the original direct suffix proof, including the method and member teardown.
        body=chunk(read(PINS,DTR),"theorem body ","end Destruction")
        body="open Destruction (rest dispatch restoreSite)\n\n"+unique(body,"theorem body ","theorem work ")
    return dict(context=setup,current=law,partition=partition,suffix=body,finish=end,
                close="end GrowthReplay.LiveCall\n")


GROWTH_LINK="""import ActiveInput
import InteractionClient
import InteractionCleanupRun

namespace GrowthReplay.LiveCall
open Theseus Library Library.Mini Mini.Grow Framework.LifetimeGrowth Logic Logic.Indexed
variable {p : Program}

theorem retireAt (link : Header.Linked library p) : InteractionCleanup.Retire p := by
  intro m s q b k vs
  exact finish (k:=k) (vs:=vs) link

theorem operation (link : Header.Linked library p) : InteractionCleanup.Operation p :=
  InteractionCleanup.run link (InteractionLoop.explicit link) (retireAt link)

theorem spec : Grow.Spec program concrete concretePlan Tracked.Members :=
  InteractionCleanup.spec (operation linked)

theorem complete : Caller.Complete program 42 :=
  InteractionClient.complete @operation @retireAt

theorem verified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  complete.verified

end GrowthReplay.LiveCall
"""

GROWTH_REVIEW="""import ActiveResult
import InteractionLink
import Theseus.Library.Mini.Witness

namespace GrowthReplay.LiveCall
open Theseus Library Library.Mini Framework.LifetimeGrowth Logic Logic.Indexed
variable {p : Program} {m : Memory} {s : Site} {q : Mini.State}
    {b : Budget} {k : Code} {vs : Stack}

theorem answer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only,fun eq => eq.symm ▸ witness⟩

theorem doubleEntry (atBody : Active p m s q b k vs) :
    ¬ Ready (active m s k vs).mem s q .live ∧ s.entry ∉ releases q.items :=
  ⟨atBody.consume,atBody.pending⟩

theorem freeAtEntry (atBody : Active p m s q b k vs) :
    ¬ Expired m (active m s k vs).mem (q.owns s) := by
  intro premature
  have root : q.owns s s.root := .inl (by simp [Site.owns])
  exact atBody.unreleased ((premature _).mpr root).2

theorem stale (atBody : Active p m s q b k vs) :
    ¬ ∃ blk, (active m s k vs).mem.blocks[s.root]? = some (some blk) ∧
      blk.generation = (s.header .destroying).generation + 1 := by
  have here : (active m s k vs).mem.blocks[s.root]? = some (some (s.header .destroying)) :=
    atBody.ready.layout.vector.direct.present
  rintro ⟨blk,h,stale⟩
  rw [here] at h
  cases h
  omega

end GrowthReplay.LiveCall
"""


# In both paths the child consumes the same C++ body. The direct route
# instantiates its leaf for any stack. The cut path uses the concrete
# suspended code, the framed write, and the actual empty member scan.
LEAF="""
theorem current : Leaf body inner q.m afterInner := by
  refine Leaf.explicit (m := q.m) (a := inner.addr) (g := inner.generation)
    (b := receiver) dtor ?_ ?_ (by decide) ?_ ?_ ?_ rfl (by decide)
    ?_ assignment ?_ ?_ ?_
  all_goals intros; lifetime_eq

theorem through :
    Segment body (.live (inner.instr :: waitingCode) q.vs q.m) ready [.entered inner] :=
  current.dispose waitingCode q.vs

"""

CUT="""
theorem through :
    Segment body (.live (inner.instr :: waitingCode) q.vs q.m) ready [.entered inner] :=
  current.trans ((framedWrite 0 iprop(emp)).path.trans
    (returning.trans (children.1.trans retirement)))

"""

CLOSE="""
theorem later : Segment body ready resume [.entered outer] :=
  (sibling.dispose (rest q.ex q.k) q.vs).trans release

theorem joined : Segment body (initial body) resume (Failure.word [inner,outer]) :=
  queued.trans (through.trans later)

end Composition.ActiveCut.LiveCall
"""


def failure(cuts):
    first,rest=source("ActiveCut"),source("ActiveCutResume")
    base="import ActiveCutResume\n\nnamespace Composition.ActiveCut.LiveCall\n"
    base+=chunk(rest,"open Theseus ","def finishCode ")+"open Iris Iris.BI\nlocal bi (IProp CppGF)\n\n"
    body=unique(chunk(first,"theorem writeInner ","theorem retained "),"theorem writeInner ","theorem assignment ")
    if not cuts:
        return dict(context=base,body=body,current=LEAF,suffix=CLOSE)
    entry=unique(chunk(first,"theorem entered ","theorem writeInner "),"theorem entered ","theorem current ")
    frame=chunk(rest,"theorem writeFrame ","/-- Record the actual scan")
    frame=unique(frame,"theorem writeFrame ","theorem framedWrite ")
    frame=unique(frame,"(writeInner ","(assignment ")
    child=chunk(rest,"theorem returned ","def nextBlock ")
    for old,new in (("returned","returning"),("scanned","children"),("finished","retirement")):
        child=unique(child,"theorem "+old+" ","theorem "+new+" ")
    return dict(context=base,body=body,current=entry,frame=frame,children=child,cut=CUT,suffix=CLOSE)


def failure_link():
    end=source("ActiveCutEnd")
    return """import ActiveInput
import Theseus.Logic.Start

namespace Composition.ActiveCut.LiveCall
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery Iris Iris.BI
open scoped CoreLife.Validator
local bi (IProp CppGF)

"""+unique(chunk(end,"theorem caught ","theorem remaining "),"complete.trans answer","joined.trans answer")+"""
theorem verified : VerifiedMain body (· = 24) (fun _ => False) := by
  intro γ
  apply entire.wp
  apply wp_end
  unfold Logic.results
  iintro _
  ipureintro
  rfl

"""+chunk(source("ActiveFrameMain"),"theorem histories ","end Composition.ActiveCut")+"end Composition.ActiveCut.LiveCall\n"


FAILURE_REVIEW="""import ActiveResult
import ActiveFrameMain
import ActiveCutControls

namespace Composition.ActiveCut.LiveCall
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery

theorem doubleEntry :
    CoreLife.outgoing body (.live (inner.instr :: inside.code) inside.stack inside.mem) =
      [.final (.fault (.ub "destructor already running"))] :=
  atEntry.1

theorem freeAtEntry :
    inside.mem.free false (.ptr inner.addr) =
      .error (.ub "destructor already running") ∧ ¬ Released afterOuter [inner,outer] [] [] :=
  ⟨atEntry.2.1,earlyRelease⟩

theorem stale : ¬ Ticket.Eligible {outer with generation := outer.generation+1} afterInner := by
  obtain ⟨_,here,_,_,generation,_⟩ := sibling.eligible
  rintro ⟨_,stale,_,_,bad,_⟩
  change afterInner.blocks[outer.addr.block]? = _ at stale
  rw [here] at stale
  cases stale
  change _ = outer.generation + 1 at bad
  omega

end Composition.ActiveCut.LiveCall
"""


def trial_growth(cuts):
    api=G+"InteractionCleanup."
    old=[G+n for n in ("execute","install","enter","suffix","retire","beforeFree","InteractionLink",
                       "InteractionLoop.inferred")]
    old+=[api+n for n in ("direct","manual","composed","both","composedCleanup","inferredLoop")]
    old+=[M+"Destruction.body",M+"witness","Theseus.initial_sound"]
    advance=[A+x for x in ("current","work")]+[M+"Destruction.active",M+"Backing.dropTable",M+"usingPlan.retire"]
    if cuts:
        advance+=[A+"emptyTable",G+"call",G+"AtFree.releaseTable",G+"retirement",
                  "Theseus.Framework.LifetimeGrowth.IndexedCut.bind"]
    else:
        advance+=[M+"discard"]
        old+=[A+"emptyTable",G+"call",G+"retirement",G+"AtFree.releaseTable"]
    common=[A+"retireAt",A+"finish",*advance,G+"InteractionLoop.explicit",api+"run",api+"unwind",
            api+"recover","Theseus.Framework.Retirement.raised"]
    # Commit uses the existing destructor on its success path. The local
    # proof and the cleanup passed to unwind must still be independent.
    installed=[x for x in old if x!=M+"Destruction.body"]
    success=["Theseus.Applications.Rebuild."+x for x in ("commit","Publication.finish","Publication.cleanup")]
    success+=[M+"destroy",M+"Destruction.body"]
    checks=[(A+"finish",old,advance),(A+"retireAt",old,[A+"finish",*advance]),
            (A+"operation",installed,[*common,*success]),
            (A+"spec",installed,[A+"operation",api+"spec"]),
            (A+"verified",installed,[A+"operation",A+"complete",G+"InteractionClient.complete",
                G+"InteractionClient.install",G+"runClient",*common]),
            (A+"answer",[G+"InteractionLink"],[A+"verified",M+"witness","Theseus.Logic.VerifiedMain.only"])]
    types=[(A+"current",G+"enter"),(A+"work",G+"suffix"),(A+"finish",G+"retire"),
           (A+"retireAt",api+"manual"),(A+"operation",api+"direct"),(A+"spec",api+"directSpec"),
           (A+"verified",G+"InteractionLink.directVerified")]
    if cuts:
        types.append((A+"emptyTable",G+"beforeFree"))
    groups=[([INPUT],old,[A+"finish",*advance]),([LINK],installed,[A+"verified",A+"spec",*common]),
            ([OUT],[G+"InteractionLink"],[A+"answer",G+"Active.pending",G+"Active.consume",G+"Active.unreleased"])]
    return checks,types,groups


def trial_failure(cuts):
    old=["Composition.failedBody","Composition.insideInner","Composition.Reachable","Composition.Controls",
         LC+"Certified","Theseus.RollbackTrace.record"]
    old+=[F+x for x in ("complete","entered","writeInner","returned","scanned","finished",
                        "suffix","active","caught","answer","entire","verified","histories")]
    branch=[B+"assignment",B+"current"]
    types=[(B+"assignment",F+"writeInner"),(B+"joined",F+"complete"),(B+"caught",F+"caught"),
           (B+"entire",F+"entire"),(B+"verified",F+"verified"),(B+"histories",F+"histories")]
    if cuts:
        # The audit's exact-name negative control targets the common frame
        # rule. The assignment also has reachable private proof auxiliaries.
        branch=[LC+"Fragment.frame",*branch,B+"framedWrite",B+"returning",B+"children",B+"retirement",
                LC+"Fragment.lift"]
        types.extend([(B+x,F+y) for x,y in (("current","entered"),("framedWrite","writeFrame"),
                      ("returning","returned"),("children","scanned"),("retirement","finished"))])
    else:
        branch+=[LC+"Leaf.explicit",LC+"Leaf.dispose"]
        old+=[B+"framedWrite",LC+"Fragment.frame"]
    full=[B+"through",B+"later",F+"queued",F+"sibling",F+"release",*branch]
    checks=[(B+"through",old,branch),(B+"joined",old,full),
            (B+"verified",old,[B+"entire",B+"joined",B+"caught",B+"answer",*full]),
            (B+"histories",old,[B+"entire",LC+"progress","Theseus.Logic.Segment.factor"])]
    groups=[([INPUT],old,[B+"joined",*full]),([LINK],old,[B+"verified",B+"histories"]),
            ([OUT],[F+"verified",F+"histories"],[B+"stale",B+"freeAtEntry",B+"doubleEntry",
                                                F+"atEntry",F+"earlyRelease",F+"sibling"])]
    return checks,types,groups


class Active(Reviewed):
    ROW,SELF,PINS="active",SELF,PINS
    POLICY="fb521bf6f57baa53967a63e7557eaf008e7749394c53d5486ca2d3918937153d"
    SITES,ARMS=["growth","failed-body"],["direct","active-cut"]
    MEASURED,AUDIT=INPUT,CHECK
    EMBEDDED={M+"Library":["examples/library/mini_vector.hpp"],
              M+"Program":["examples/library/vector.cpp","examples/library/mini_vector.hpp"],
              BODY:["examples/library/body_failure.cpp"]}

    def support(self):
        graph,native=b.support("growth-combinations","active-cut","active-frame")
        add(graph,PARTS,True)
        graph[M+"Witness"]=dict(graph[M+"Witness"],compile=True)
        return graph,native

    def archives(self,site):
        if site=="growth":
            return {DTR,DIR+"GrowthActive.lean"}
        return {DIR+n+".lean" for n in ("ActiveCut","ActiveCutResume","ActiveCutEnd","ActiveFrameMain")}

    def inputs(self,case,slot,texts):
        read(PINS,BASE+"b1_projected_laws.py")
        if BODY not in case["graph"]:
            return super().inputs(case,slot,texts)
        # The old single-source translator used "Source", before named multi-input stamps.
        legacy=self.EMBEDDED[BODY][0]
        module=case["graph"][BODY]["path"]
        stamps=[x for x in read(PINS,module).splitlines() if x.startswith("-- ") and " SHA256 " in x]
        same(stamps,["-- Source SHA256 "+PINS[legacy]],"body stamp")
        files=self.archives(slot["case"])|{legacy,BASE+"b1_projected_laws.py"}
        files.update(x["path"] for x in case["graph"].values() if x["path"] in PINS)
        for f in files:
            read(PINS,f)
        return files

    def design(self,folder,slot,deps):
        texts,case=super().design(folder,slot,deps)
        if slot["case"]=="failed-body":
            # Lean shares a reflexivity proof named writeFrame._proof_1
            # with the sibling. Forbid the frame via its necessary write
            # and check the implication in the very same environment.
            texts[CHECK]=unique(texts[CHECK],"  let env ← getEnv\n",
                "  let env ← getEnv\n"
                "  checkPass env [``Composition.ActiveCut.writeFrame] [] "
                "[``Composition.ActiveCut.writeInner]\n")
        return texts,case

    def boundary(self,case,site,arm):
        same(case["native"],{},"fixed translations")
        prefix=b.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(prefix["order"])],prefix["order"],"measured prefix")
        visible=set(prefix["graph"])
        need(visible.isdisjoint({LINK,OUT,CHECK,M+"Witness","InteractionLink","InteractionClient",
             "InteractionCleanupRun","ActiveCutControls","ActiveFrameMain","ActiveCutEnd"}),"late results visible")
        need(("GrowthActive" if site=="growth" else "ActiveCutResume") in visible,"active support")
        same(sorted(set(self.EMBEDDED)&set(case["graph"])),[M+"Library",M+"Program"] if site=="growth"
             else [BODY],"active source roles")

    def endpoints(self,slot):
        if slot["case"]=="growth":
            return dict(law=[A+"current"],active=[A+"work"]+([A+"emptyTable"] if slot["arm"]=="active-cut" else []),
                        cleanup=[A+"finish",A+"retireAt"],operation=[A+"operation",A+"spec",A+"verified",A+"answer"])
        path=[B+"framedWrite",B+"children",B+"retirement"] if slot["arm"]=="active-cut" else []
        return dict(law=[B+"assignment",B+"current"],active=[B+"through",*path],
                    cleanup=[B+"later",B+"joined",F+"withheld",F+"reclaimed"],
                    operation=[B+"entire",B+"verified",B+"histories"])

    def controls(self,slot):
        ns=A if slot["case"]=="growth" else B
        return {"proof:double-entry":[ns+"doubleEntry"],"proof:free-at-entry":[ns+"freeAtEntry"],
                "proof:stale-generation":[ns+"stale"]}

    def sections(self,site,arm):
        need(site in self.SITES and arm in self.ARMS,"active case")
        return (growth if site=="growth" else failure)(arm=="active-cut")

    def body(self,site,arm):
        slot=dict(case=site,arm=arm)
        names=flatten(self.endpoints(slot))+flatten(self.controls(slot))
        link,review=(GROWTH_LINK,GROWTH_REVIEW) if site=="growth" else (failure_link(),FAILURE_REVIEW)
        return {INPUT:"".join(self.sections(site,arm).values()),LINK:link,OUT:review+prints(names)}

    def evidence(self,site,arm):
        return (trial_growth if site=="growth" else trial_failure)(arm=="active-cut")


assign=Active()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
