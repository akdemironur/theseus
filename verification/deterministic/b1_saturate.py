"""Fixed public offsets and reversal under two equality proof procedures."""

import b1_traces as t

PINS = {
    "tests/framework/pure/SaturateDirected.lean": "56121a4eb91d5c25f3f52e232972a5d9cb861eceaec42aa97f17f86f091080f7",
    "tests/framework/pure/SaturateReplay.lean": "99fb1a6af59fe716d391b36f41f2d8f9b9aa07b7eb3078f1bc364dadb507d859",
    "tests/framework/pure/SaturateControls.lean": "375693cfa379f04de91bce1004427e7c2929cc2f4c4cbabb064bce406d7b927b",
    "tests/framework/pure/SaturateProposals.lean": "ed3753cff71bcc5d01a2678e7a22b53d3f914d7f6458105fac132c84e262c21b",
    "tests/framework/pure/SaturateAudit.lean": "7f74d02ed47652dbc1d17696096f8b4c87e3751a4932f366c2c5deed442ae82c",
    "Theseus/Framework/Saturate.lean": "2714152204cdf6179dbbd944d30aba33fb9338b9f97ba4b0587cea87baf58345",
    "Theseus/Framework/SaturateGraph.lean": "c15a54ed8cfc7f60de7d3610f8df470268387ace25da48c411624c3390a59941",
    "tests/framework/pure/SaturateSites.lean": "abf0c5a7aec0049972475ed845b83bc99e5a22df205e3f0ba093f11964ca672e",
}
DIR="tests/framework/pure/Saturate"
FW="Theseus.Framework.Saturate"
NS="Theseus.Tests.Islands."
SITE="tests.framework.pure.SaturateSites"
DATA,INPUT,GRAPH,REJECT,AUDIT=("IslandData","IslandInput","IslandSearch","IslandReject","IslandAudit")
COST={"queue":(15,9,6,8,5),"reverse":(13,8,5,7,4)}


def cut(name,*spans):
    return t.read(DIR+name+".lean",*spans)


def compiled(s):
    return s["arm"]=="congruence"


def queue(s):
    return s["case"]=="queue"


def names(s):
    arm=NS+("Replay." if compiled(s) else "Directed.")
    return (arm+"advance",arm+"pop","offset","head") if queue(s) else (
            arm+"progress",arm+"reverse","sequence","turn")


def paths(offset):
    return cut("Replay",(8,9),(13,16)) if offset else cut("Replay",(10,11),(17,21))


def operation(s,reference=False):
    return cut("Directed",(16,21) if queue(s) else (23,30)) if reference or not compiled(s) else (
           cut("Replay",(28,33) if queue(s) else (35,42)))


def projection(s):
    if compiled(s):
        return (t.imported([DATA])+cut("Replay",(5,7),(22,24) if queue(s) else (25,27))+
                operation(s)+"\n"+cut("Replay",(44,44)))
    return (cut("Directed",(1,5),(6,10) if queue(s) else (11,15))+
            operation(s)+"\n"+cut("Directed",(32,32)))


def proposals(s):
    _,_,island,stem=names(s)
    cost=COST[s["case"]][3]
    return (t.imported([DATA,FW+"Graph"])+cut("Proposals",(7,9),
            (10,12) if queue(s) else (13,15),(16,18) if queue(s) else (19,21))+
            f"theorem witnessCost : {stem}Path.cost = {cost} := by decide\n"+
            cut("Proposals",(23,23) if queue(s) else (24,24),(25,26)))


def controls(s):
    # Preserve the independent cyclic and cross-domain challenges. Supply no
    # second equality proof when testing the arithmetic of the concrete lookup.
    out=t.imported([INPUT,FW])+cut("Controls",(3,5))
    for axis in [True,False]:
        if not compiled(s) or axis!=queue(s):
            out+=paths(axis)
    return out+t.once(cut("Controls",(6,45)),"  advance 3 (by decide) _ _","  by decide")


def audit(s,mods,names_to_check):
    eq,root,island,stem=names(s)
    # Compare against the directed statement even on the graph replay arm.
    cut_expected=operation(s,True)
    op=cut_expected.split("theorem ",1)[1].split(" ",1)[0]
    claim=cut_expected.split(" :=\n",1)[0].replace("theorem "+op+" ", "private def expected : Prop := ∀ ")
    claim=t.once(claim,(" : Pop.VC" if queue(s) else " :\n    Reverse.VC"),", "+("Pop.VC" if queue(s) else "\n    Reverse.VC"))
    for hyp in ("link","inside","rep","limit","turn","space","order"):
        claim = claim.replace("("+hyp+" :", "(_"+hyp+" :")
    blocked=(["Theseus.Tests.Islands.Directed"] if compiled(s) else
             ["Theseus.Tests.Islands.Replay",FW])
    deps=["Pop.checked","Pop.index","PureSites.nextHead","Fin.cast","Queue.Source.pop_def"] if queue(s) else [
        "Reverse.checked","Reverse.stitchReady","IntList.reverse_step","IntList.Source.reverse_def",
        "IntList.Turn.step","IntList.Turn.finish","List.reverse_perm"]
    graph=""
    if compiled(s):
        deps.extend(["Replay."+stem+"Path","Proof.replay","rootSound"])
        graph=f"""
  checkPass env [``Replay.{island}Edges] [`Theseus.Tests.Islands.Directed, ``{root}]
    [``Graph.propose,``Graph.saturate,``Graph.merge,``Graph.Graph.checked,``Graph.Graph.sound,
     ``Proof.check,``Replay.{stem}Path]
  checkModules env [`IslandSearch] [``{root}] [``Replay.{island}Edges,``Replay.witnessCost]
"""
    bans=", ".join("`"+name for name in blocked)
    return (t.imported([REJECT]+([GRAPH] if compiled(s) else [])+["tests.framework.AuditModules"])+
            "namespace Theseus.Tests.Islands\n"+claim.replace(", \n",",\n")+"\n\nopen Lean Framework.Saturate Library\n"+t.assumptions(names_to_check)+t.compare_type(root,"expected")+f"""
set_option maxHeartbeats 25000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let denied := [`Theseus.Applications,``IntList.reverse_progress,``IntList.Turn.ready,
    ``Circular.slot_advance,``Circular.Represents.advance,`Theseus.Framework.Saturate.Graph,{bans}]
  checkPass env [``{root}] denied {t.quoted([eq,*deps])}
  checkModules env [`IslandInput] denied [``{root}]
  checkModules env [`IslandReject] [``{root}] [``Replay.cyclicRejected,``Replay.staleCells,
    ``Replay.capacityCounterexample,``Replay.reversedOrder]
"""+graph+t.report(mods,s)+"\nend Theseus.Tests.Islands\n")


class Saturate(t.Review):
    ROW="saturate"
    POLICY="e4f4df08e863e24624b31cb5eff546364e2b86c10563a6dec386206affdccf5d"
    SELF=t.p.BASE+"b1_saturate.py"
    SITES,ARMS=["queue","reverse"],["directed","congruence"]
    CHARGES=["equations","e-classes","dependent-casts"]
    MEASURED,AUDIT,PINS,JOB=INPUT,AUDIT,PINS,"pure"

    def endpoints(self,s):
        eq,root,island,_=names(s)
        return {"pure":[eq],"equality":[NS+"Replay."+island+"Edges"] if compiled(s) else [eq],
                "operation":[root]}

    def target(self,s):
        return names(s)[1]

    def controls(self,s):
        def group(keys):
            return [NS+"Replay."+n for n in keys.split()]
        return {"proof:unproved-cast":group("capacityCounterexample capacitiesDistinct wrongListDomain"),
                "proof:effect-crossing":group("priorOffset staleCells reversedOrder mixedPath"),
                "search:cyclic-equation":group("cyclicEndpoint cyclicRejected")}

    def roots(self,s):
        eq,root,island,_=names(s)
        graph=([NS+"Replay."+n for n in (island+"Graph",island+"Edges","witnessCost",island+"Exhaustion")]
               if compiled(s) else [])
        return [eq,root,*graph,*(k for vals in self.controls(s).values() for k in vals)]

    def lean(self,s):
        texts={}
        if compiled(s):
            texts[DATA]=cut("Replay",(1,7))+paths(queue(s))+cut("Replay",(44,44))
        texts[INPUT]=projection(s)
        texts[REJECT]=controls(s)
        if compiled(s):
            texts[GRAPH]=proposals(s)
        texts[AUDIT]=audit(s,list(texts),self.roots(s))
        return texts

    def scope(self,s,case,active):
        t.need(all(m not in active["graph"] for m in (FW+"Graph",GRAPH,REJECT)),"optimizer in proof")
        t.same(FW in active["graph"],compiled(s),"replay scope")
        t.same(GRAPH in case["graph"],compiled(s),"proposal coverage")
        t.need(not any(m.startswith("tests.framework.pure.Saturate") and m!=SITE
                       for m in case["graph"]),"completed saturation visible")

    def charges(self,s):
        return {"equations":[INPUT]+([DATA,FW] if compiled(s) else []),
                "e-classes":[GRAPH,FW+"Graph"] if compiled(s) else [],
                "dependent-casts":[SITE,REJECT]}

    def evidence(self,s,texts):
        if not compiled(s):
            return dict(graph=None,rewrites=3 if queue(s) else 2)
        nodes,classes,merged,cost,fuel=COST[s["case"]]
        _,_,island,path=names(s)
        t.need(f"some ⟨{nodes},{classes},{merged},{path}Path⟩" in texts[GRAPH] and
               f"Graph.propose .{island}" in texts[GRAPH] and
               f"{path}Path.cost = {cost}" in texts[GRAPH] and
               f" {fuel}).isNone" in texts[GRAPH],"unbound graph profile")
        return dict(graph=dict(nodes=nodes,classes=classes,merged=merged,proofCost=cost,exhaustedAt=fuel),
                    rewrites=None)


runner=Saturate()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check
