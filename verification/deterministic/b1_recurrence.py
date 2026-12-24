"""Old-value normalization against induction on the same typed updates."""
from b1_projected_laws import Reviewed, PARTS, add, unique, chunk, read, prints, flatten
from b1_projection import BASE, need, same
import b1_projection as b

SELF=BASE+"b1_recurrence.py"
INPUT,OP,OUT,CHECK="TrajectoryInput TrajectoryOperation TrajectoryObserve TrajectoryReview".split()
TEST="Theseus.Tests."
D=TEST+"Trajectory."
CASES=TEST+"RecurrenceCases."
CTRL=TEST+"RecurrenceControls."
ENGINE="Theseus.Framework.Recurrence."
DIR="tests/framework/synthesis/"
PINS={
    "Theseus/Framework/Recurrence.lean": "d8e227dd4b187efc59bba60a7cdc0970a6caecf44ced28e74505dd0852550288",
    "examples/library/int_list.hpp": "8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "tests/framework/synthesis/Recurrence.hpp": "e12715718d1ffa94657764ba712793901f6fe343b27d4e5e51f508c30d8f397a",
    "tests/framework/synthesis/RecurrenceActivation.lean": "84138274807c243fe5463a6a6297693237191b5336bfeab9b8dbb5034f19aa8f",
    "tests/framework/synthesis/RecurrenceCall.lean": "17770104a189d462bd5e7272ff57f251588c8dc4e05cd91df130805a4b63370a",
    "tests/framework/synthesis/RecurrenceCases.lean": "7691a62b25fcafe6e7f65f6ef67162948da8ffd53b1468f205b9425beef45a25",
    "tests/framework/synthesis/RecurrenceChecksum.lean": "06ad6ec65e36984c7f748a73a197bafc91be1ce2ff4d5ed75d9f2f1ebe5f7c63",
    "tests/framework/synthesis/RecurrenceControls.lean": "b7eb411e3192ca288aa832e34b60db66f0eeaca40234d5d835ce64d299d0c810",
    "tests/framework/synthesis/RecurrenceFrame.lean": "06cddf28d43c762ab9425f29307d889000633a1c87d2799a2a1d17dcc22f015b",
    "tests/framework/synthesis/RecurrenceLoop.lean": "166471523eaa02dec53637dcd01ab62bab1dfbceb973a64309a320be804841b6",
    "tests/framework/synthesis/RecurrencePhysical.lean": "aeee410c7a90c32ebd8b4094d73bb775271388364bf2ee09bc1222a22a1d2b5a",
    "tests/framework/synthesis/RecurrenceSeries.lean": "437f794c4a8f8d19277452403eeb654d570cba7bee0b3466766f6c1383002cc2",
    "tests/framework/synthesis/RecurrenceSeriesCall.lean": "d52dd69da9b98b50c5f5e3e1e26280abab72d8438143024ef623f58340e2bea8",
    "verification/deterministic/b1_projected_laws.py": "c38e12147a330f42717275e3d2c6fb6da4a0612fdb9d58e78a6ef83a1286de30"
}


def source(mod):
    return read(PINS,DIR+"Recurrence"+mod+".lean")


def active(site):
    return TEST+"Recurrence"+site.title()+"."


def edit(text,*changes):
    for old,new in changes:
        text=unique(text,old,new)
    return text


def measured(site,synth):
    series=site=="series"
    setup="import "+("RecurrenceCases" if series else "RecurrenceChecksum")+"\n\n"
    setup+="""namespace Theseus.Tests.Trajectory
open Framework Framework.Recurrence Logic Logic.Indexed RecurrenceSource RecurrenceCases

"""
    solve=f"""theorem solution (k : Nat) :
    {site}.pair.Closed RecurrenceCases.zero k ({site}.pair.run RecurrenceCases.zero k) := """
    induction=""
    if synth:
        solve+=f"{site}.pair.closed _ _\n"
    else:
        # Project the existing direct control *proof*, never its compiled theorem.
        src=source("Controls")
        induction=chunk(src,"theorem direct"+site.title()+" ",
                        "theorem directChecksum " if series else "theorem wrongOrder ")
        induction=unique(induction,"theorem direct"+site.title()+" ","theorem directRun ")
        solve+=f"""by
  let u := {site}.pair.run RecurrenceCases.zero k
  have formula := directRun k
"""
        if series:
            solve+="""  change u.x = 2*k ∧ u.y = 3*(k : Int)*k - 2*k at formula
  obtain ⟨hx,hy⟩ := formula
  constructor
  · change u.x = 0 + 2*k
    omega
  · change 2*(u.y-0) = 2*(k : Int)*(3*0+1)+3*2*k*((k : Int)-1)
    grind
"""
        else:
            solve+="""  change u.x = k ∧ 2*u.y = (k : Int)*(k+1) at formula
  obtain ⟨hx,hy⟩ := formula
  constructor
  · change u.x = 0 + 1*k
    omega
  · change 2*(u.y-0) = 2*(k : Int)*(1*0+1)+1*1*k*((k : Int)-1)
    grind
"""
    invariant=f"""
variable {{u : Point}} {{k : Nat}}

theorem advance (inv : {site}.pair.Closed RecurrenceCases.zero k u) :
    {site}.pair.Closed RecurrenceCases.zero (k+1) ({site}.pair.step u) := by
  have eq := {site}.pair.unique inv (solution k)
  rw [eq]
  exact solution (k+1)

"""
    origin="old" if series else "updated"
    one=chunk(source("Cases"),"theorem "+site+"Step ","  "+origin+".apply inv live")
    one=unique(one,"theorem "+site+"Step ","theorem machine ")
    one=one.replace(".Closed zero ",".Closed RecurrenceCases.zero ")
    if synth:
        one+=f"  {origin}.apply inv live ({site}Safe inv bound)\n"
    else:
        one+=f"""  by
  obtain ⟨out,effect⟩ := Slots.execute (p := program) live ({site}Safe inv bound)
  exact ⟨{origin}.replay,out,effect,advance inv⟩
"""
        one=unique(one,":=\n  by\n",":= by\n")
    rank="""
theorem dropRank {n : Int} (more : u.x < n) :
    intervalRank n (series.pair.step u) < intervalRank n u :=
  intervalDrop (w := series.pair) more (by change (0 : Int) < 2; decide)
""" if series else """
open RecurrenceChecksum

theorem dropRank {a b : Index} (step : Move a b) :
    b.todo.length < a.todo.length := by
  cases step
  exact Nat.lt_succ_self _
"""
    return dict(context=setup,induction=induction,law=solve,invariant=invariant,step=one,rank=rank,
                close="\nend Theseus.Tests.Trajectory\n")


def block(site,file,scope,proof):
    """Reopen a fresh namespace per original binder block, keeping section parameter order."""
    dest=active(site)+"Trial"
    return ("namespace "+dest+"\n"+chunk(source(file),"open Framework ",scope)+proof+
            "\nend "+dest+"\n\n")


def series_operation():
    src=source("Series")
    first=chunk(src,"variable {e : Env}","theorem guard ")
    first+=chunk(src,"theorem body ","def total ")
    first+=chunk(src,"theorem traverse ","#print axioms")
    first=edit(first,("theorem body ","theorem doBody "),(":= seriesStep ",":= Trajectory.machine "),
        ("theorem traverse ","theorem traverseNow "),(":= body ok.",":= doBody ok."),
        ("series.pair.preserve h.holds.1","Trajectory.advance h.holds.1"),
        ("intervalDrop (w := series.pair) (of_decide_eq_true h.checked.1.symm)\n"
         "      (by change (0 : Int) < 2; decide)","Trajectory.dropRank (of_decide_eq_true h.checked.1.symm)"))
    return "import TrajectoryInput\nimport RecurrenceSeriesCall\n\n"+block("series","Series","structure Env ",first)


def checksum_operation():
    src=source("Checksum")
    inv=chunk(src,"variable {a b : Index}","theorem cost ")
    inv+=chunk(src,"theorem Balance.preserve ","theorem Balance.split ")
    inv+=chunk(src,"theorem Balance.extend ","theorem Balance.finish ")
    inv=edit(inv,("theorem Balance.preserve ","theorem extendState "),
             ("checksum.pair.preserve h.count","Trajectory.advance h.count"),
             ("theorem Balance.extend ","theorem moveOnce "),("h.preserve .next","extendState h .next"))
    out="import TrajectoryInput\nimport RecurrenceCall\n\n"
    out+=block("checksum","Checksum","structure Index ",inv)

    src=source("Frame")
    frame=chunk(src,"variable {m out : Memory}","theorem keep ")
    frame+=chunk(src,"private theorem peel ","end Theseus.Tests.RecurrenceChecksum")
    frame=edit(frame,("private theorem peel ","private theorem peelLocal "),(":= peel run.",":= peelLocal run."),
              ("theorem pairUnderNode ","theorem updateAtNode "),(":= checksumStep ",":= Trajectory.machine "))
    out+=block("checksum","Frame","variable {m out : Memory}",frame)

    src=source("Physical")
    body=chunk(src,"variable {m mid : Memory}","theorem guard ")
    body+=chunk(src,"theorem body ","end Theseus.Tests.RecurrenceChecksum")
    body=edit(body,("theorem body ","theorem doBody "),(":= pairUnderNode ",":= updateAtNode "),
              ("inv.preserve .next","extendState inv .next"))
    out+=block("checksum","Physical","variable {m mid : Memory}",body)

    src=source("Loop")
    loop=chunk(src,"theorem traverse ","/-- All statements")+chunk(src,"theorem run ","#print axioms")
    loop=edit(loop,("theorem traverse ","theorem traverseNow "),("theorem run ","theorem runNow "),
              (":= traverse (vs",":= traverseNow (vs"),(":= Balance.extend ",":= moveOnce "),
              ("exact Balance.preserve ","exact extendState "),(":= body h.",":= doBody h."),
              ("cases h.change.1\n    exact Nat.lt_succ_self _","exact Trajectory.dropRank h.change.1"))
    return out+block("checksum","Loop","def plan ",loop)


def application(site):
    series=site=="series"
    file="SeriesCall" if series else "Call"
    src=source(file)
    if series:
        proof=chunk(src,"theorem call ","#print axioms invocation")
        proof=unique(proof,":= traverse (vs",":= traverseNow (vs")
    else:
        proof=chunk(src,"theorem call ","def post ")+chunk(src,"theorem invocation ","#print axioms framed")
        proof=edit(proof,(":= run (vs",":= runNow (vs"),("theorem framed ","theorem framedNow "),
                   ("(invocation γ live","(invokeNow γ live"))
    proof=edit(proof,("theorem invocation ","theorem invokeNow "),("theorem call ","theorem callNow "),
               (":= call (i",":= callNow (i"))
    return block(site,file,"def parameter " if series else "def callBase ",proof)


def matches(site):
    equal=[("doBody","body"),("traverseNow","traverse"),("callNow","call"),("invokeNow","invocation")]
    if site=="checksum":
        equal.extend([("extendState","Balance.preserve"),("moveOnce","Balance.extend"),
                      ("updateAtNode","pairUnderNode"),("runNow","run"),("framedNow","framed")])
    return equal


class Recurrence(Reviewed):
    ROW,SELF,PINS="recurrence",SELF,PINS
    INPUT_MODE="annotated"
    POLICY="73e433cc91c0a59f39c422e1bb8d64d96ae42ac035e026906f10ea560f74c582"
    SITES,ARMS=["series","checksum"],["induction","synthesized"]
    MEASURED,AUDIT,EMBEDDED=INPUT,CHECK,{}

    def support(self):
        graph,native=b.support("recurrence")
        add(graph,PARTS,True)
        return graph,native

    def archives(self,site):
        templates=["Cases","Controls"]+(["Series","SeriesCall"] if site=="series" else
            ["Checksum","Frame","Physical","Loop","Call"])
        return {DIR+"Recurrence"+name+".lean" for name in templates}

    def inputs(self,case,slot,texts):
        read(PINS,BASE+"b1_projected_laws.py")
        return super().inputs(case,slot,texts)

    def boundary(self,case,site,arm):
        prefix=b.links.restrict(INPUT,case["graph"],case["native"])
        same(case["order"][:len(prefix["order"])],prefix["order"],"law before physical call")
        same(prefix["native"],case["native"],"same translation")
        same(sorted(case["native"]),["RecurrenceSource"],"recurrence input")
        names=set(prefix["graph"])
        same("RecurrenceChecksum" in names,site=="checksum","inductive shape")
        need(names.isdisjoint({"RecurrenceCall","RecurrenceSeries","RecurrenceSeriesCall","RecurrenceFrame",
            "RecurrenceControls","RecurrenceLoop","RecurrencePhysical",OP,OUT,CHECK}),"late result in law")
        call=b.links.restrict(OP,case["graph"],case["native"])
        need("RecurrenceControls" not in call["graph"] and OUT not in call["graph"],"controls in operation")
        need(("RecurrenceCall" if site=="series" else "RecurrenceSeriesCall") not in case["graph"],"foreign operation")

    def sections(self,site,arm):
        need(site in self.SITES and arm in self.ARMS,"recurrence case")
        return measured(site,arm=="synthesized")

    def endpoints(self,slot):
        site=slot["case"]
        n=active(site)+"Trial."
        return dict(law=[D+"solution",D+"machine",CASES+site+"Safe"],
                    invariant=[D+"advance",CASES+site+"Formula"],rank=[D+"dropRank",CASES+"picks"],
                    operation=[n+k for k,_ in matches(site)])

    def controls(self,slot):
        bad=[CTRL+"unsafeIntermediate"] if slot["case"]=="series" else [CTRL+"lastSafe",CTRL+"tooLarge"]
        return {"proof:old-new-swap":[CTRL+"wrongOrder"],"proof:unsafe-intermediate":bad,
                "proof:unbounded-low-digit":[CTRL+"boundedEncoding",CTRL+"noUnboundedEncoding"]}

    def body(self,site,arm):
        slot=dict(case=site,arm=arm)
        names=flatten(self.endpoints(slot))+flatten(self.controls(slot))
        if arm=="induction":
            names.append(D+"directRun")
        names+=[CASES+site+k for k in ("Read","Increment")]
        proof=(series_operation() if site=="series" else checksum_operation())+application(site)
        return {INPUT:"".join(self.sections(site,arm).values()),OP:proof,
                OUT:"import TrajectoryOperation\nimport RecurrenceControls\n"+prints(names)}

    def evidence(self,site,arm):
        series,synth=site=="series",arm=="synthesized"
        n=active(site)+"Trial."
        peer="checksum" if series else "series"
        banned=[CTRL[:-1],"Theseus.Logic.VerifiedMain",active(peer)[:-1],
                CASES+peer+"Decl",CASES+site+"Step",CASES+peer+"Step"]
        types=[(D+"machine",CASES+site+"Step")]
        for local,prior in matches(site):
            types.append((n+local,active(site)+prior))
            banned.append(active(site)+prior)
        generated=[ENGINE+x for x in ("Pair.closed","Pair.preserve","Pair.normalize")]
        if synth:
            banned+=[D+"directRun"]
            requirements=generated
        else:
            banned+=[*generated,ENGINE+"Bound.apply"]
            requirements=[D+"directRun"]
            types.append((D+"directRun",CTRL+"direct"+site.title()))
        occurrence=CASES+("old" if series else "updated")
        source=[TEST+"RecurrenceSource.program",CASES+site+"Decl",CASES+site+"Site",
                ENGINE+"recognize",ENGINE+"generate",occurrence]
        execution=[ENGINE+"Slots.execute",CASES+site+"Safe",CASES+site+"Formula",
                   ENGINE+"Slots.Live.tick",ENGINE+"Slots.Live.add",*source]
        if synth:
            execution.append(ENGINE+"Bound.apply")
        else:
            execution.append(D+"advance")
        law=[D+"solution",ENGINE+"Pair.unique",*requirements]
        traverse=[D+"advance",D+"dropRank",D+"machine",n+"doBody",active(site)+"guard",*law,*execution]
        if not series:
            traverse.extend([n+"extendState",n+"moveOnce",n+"updateAtNode",active(site)+"pointers"])
        approach=n+("invokeNow" if series else "framedNow")
        outcome=[n+"callNow",n+"traverseNow","Theseus.Logic.Indexed.Rule",*traverse]
        if not series:
            outcome+=[n+"runNow",n+"invokeNow","Theseus.Logic.Indexed.Rule.frame"]
        checks=[(D+"advance",banned,law),(D+"machine",banned,execution),
                (n+"traverseNow",banned,traverse),(approach,banned,outcome)]
        groups=[([INPUT],banned,[D+"machine",D+"advance",D+"dropRank",*requirements]),
                ([OP],banned,[approach,*outcome])]
        return checks,types,groups


assign=Recurrence()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check
