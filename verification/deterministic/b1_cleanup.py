"""Public lifetime comparisons. A measured input precedes controls, witnesses and type checks."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_projection as p
from b1_projection import ROOT, BASE, n, need, same, digest

SELF = BASE+"b1_cleanup.py"
DIR = "tests/framework/lifetime/"
SITES = ["recover","growth","stop","catch"]
DIRECT, EXPLICIT, DERIVED = ARMS = ["direct","explicit-composition","derived-schedule"]
MEASURED, CONTROL, AUDIT = "CleanupInput CleanupReject CleanupAudit".split()
LB = "Theseus.Framework.LifetimeBoundary."
BR, GR = "BoundaryReplay.", "GrowthReplay."
RC, IC = BR+"Recovery.", GR+"InteractionCleanup."
MINI = "Theseus.Library.Mini."
STOP = "Theseus.Applications.Stop."
BOUNDARIES = {"stop":("strict","true",4),"catch":("permitted","false",5)}
# Only checked-in translations. No translation or freshness timing is inferred.
NATIVE = {
    "Theseus.Library.Guard.Library":["examples/library/restore.hpp"],
    "Theseus.Library.Guard.Recovered":["examples/library/recovered.cpp","examples/library/restore.hpp"],
    MINI+"Library":["examples/library/mini_vector.hpp"],
    MINI+"Program":["examples/library/vector.cpp","examples/library/mini_vector.hpp"],
    "Theseus.Library.Recovery.Body":["examples/library/body_failure.cpp"],
    **{"Theseus.Applications.Stop"+s.title():["tests/framework/"+s+".cpp"]
       for s in ("strict","permitted","gate","declined")},
}
PINS = {
    "Theseus/Library/Guard/Library.lean": "cdb1de8d4b2bfa4a52577ce3070e208c160dad96fc3a9cf5b15766048b9e0baf",
    "Theseus/Library/Guard/Recovered.lean": "0dfa520ef8e317020ad3948227be00d38bf6c734fcc85abdc1a8453ea8e6411b",
    "Theseus/Inputs/Mini.lean": "fd2d046816f76333b6af4f4cb9526710ec4430ccf8831df0599edc6050f72ffd",
    "Theseus/Library/Mini/Library.lean": "13af97f556f4fbca4a2d398cd9ce9fb188407881bc9486ff18c84fecbc4a1587",
    "Theseus/Library/Mini/Program.lean": "fd29971e8adfccd69d2023336c077f9fea8a6e8ef7f6728483a47d2787f21615",
    "Theseus/Library/Recovery/Body.lean": "e41c678849e954fe34329264370a6e7d3eee892d0e6d64d3f3e96e0df6f5fb24",
    "Theseus/Applications/StopStrict.lean": "53f5d8957aab77ac7f7615e9cb35a7400e84d6770721d38dd5ffffd9524f76fd",
    "Theseus/Applications/StopPermitted.lean": "8af063a9888e6f4980edd690073d1bd5af3a204e5e51873ffc8f0dde6f4635b9",
    "Theseus/Applications/StopGate.lean": "0764a35eb48e29fe7bc3b45223ac7b4d57c8b04874ce7ead5ec12c77df8cbc3e",
    "Theseus/Applications/StopDeclined.lean": "7b57441897645245f331e07531bb8aef5cc4235bb298a7b64b4ed2f92c4f8a1c",
    "tests/framework/lifetime/BoundaryApplications.lean": "ca92fadca6c73883be6c06f31e1f5776cc0e4b2a50b0c892edc8028db9e0bc8d",
    "tests/framework/lifetime/BoundaryMode.lean": "c54031d7a612fd75f5e11ea94e45aa9bae58c11d5d43be044ba57a3c114d5c9c",
    "tests/framework/lifetime/BoundaryRecovery.lean": "abb6765a3d385f4ce43c9e3d09e683029aa8b7ade62b4da360e978a18ee9c812",
    "tests/framework/lifetime/BoundaryControls.lean": "676c3f0d97e868ecbf9c14a7b4af1c9573d17d7f0181b8211e46e523ffa1241d",
    "tests/framework/lifetime/BoundaryLink.lean": "2103e7be7a0ccc00d3796f1e2f3eb7a5db0ddd5dc22b3bcae9b998d3a62ab45c",
    "tests/framework/lifetime/GrowthPrefix.lean": "2b4e2cb30d9c7ffdcb540c41c9069c085c2316262391b4a681e548ad2903ff28",
    "tests/framework/lifetime/GrowthActive.lean": "44b880fae7ffda233b472fed6b1d063f2fcf7e0a791cf3339bec0ff820538af7",
    "tests/framework/lifetime/InteractionCleanup.lean": "8463b405adc092fd27737a169be063dade2c1820c7769978cc90d52523f0efff",
    "tests/framework/lifetime/InteractionCleanupRun.lean": "084c6b4a5910ec4d36e11d3c386ec47d3bbff0b952dc3bf92d339dbf5e145e43",
    "tests/framework/lifetime/InteractionCleanupFill.lean": "8f765919d328412497174a82bce8fcee4cd9d42cec992b2cf8abac28fa2b5ffa",
    "tests/framework/lifetime/InteractionClient.lean": "cf4afc69beef610d28128d8edcd7b44f66df0c8e4d17d884ba35d8446376f4cd",
    "tests/framework/lifetime/InteractionLink.lean": "ca3b03c329c94a30e3c66568d993141a890a856bb8b67956fa4fea3afb3747a2",
    "tests/framework/lifetime/ActiveCutControls.lean": "54cd7c3397355297500e20c57af5743544b899d8d93955fed72f74d36d96e249",
    "tests/framework/AuditModules.lean": "2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/KernelDeps.lean": "2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "Theseus/Framework/LifetimeBoundary.lean": "7ba073361975ab6b30626c20f42485df3a8c81016194cdcc054a435c1174f0c7",
    "Theseus/Framework/Cleanup.lean": "0ebf7eb5e3ccd3647e121f46cb5fd78ff46983917c6045c89bdb7c2bb523b100",
    "Theseus/Framework/LifetimeGrowth.lean": "c2fabfd288fae60e692943c7d3486c318ed37ef6095446dc16e98e372f4297c2",
    "Theseus/Library/Mini/Witness.lean": "5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "Theseus/Applications/RecoverWitness.lean": "2839d8c62b8a34f93836bae1b6cd1a891800f9ffcf5452ae5006c577eedac67a",
    "Theseus/Applications/StopWitness.lean": "d45dbc7b8234bc694ae4a349df53fd1fd9f0891c3e72a11dc8a0d9349a8f2adb",
    "Theseus/Library/Mini/Destruction.lean": "41a99c613b6f7b23ec609ca32f756840f3cbada5dc7d5ece6857570a9c6fc5b5",
    "Theseus/Logic/GuardIris.lean": "2daea85990de2c62c55fb379b722453f431a0b5f030f1f537a1ddbadc5beeada",
}


def code(module, *ranges):
    name = DIR+module+".lean"
    data = (ROOT/name).read_bytes()
    same(n.cov.digest(data),PINS[name],"projection origin "+module)
    lines = data.decode().splitlines(True)
    return "".join("".join(lines[i-1:j]) for i,j in ranges)


def substitute(text, *edits):
    for old,new in edits:
        same(text.count(old),1,"recipe fragment "+old)
        text = text.replace(old,new)
    return text


def mode(slot):
    site,arm = slot["case"],slot["arm"]
    need(site in SITES and arm in ARMS,"cleanup selection")
    return site,arm


def space(site):
    return {"recover":RC,"growth":GR}.get(site,BR)+"LocalCleanup."


def endpoints(slot):
    site,_ = mode(slot)
    ns = space(site)
    if site=="recover":
        names = [RC+"scalar",ns+"clean",ns+"observed",ns+"linked"]
    elif site=="growth":
        names = [GR+"enter",ns+"release",ns+"verified",ns+"operation"]
    else:
        names = [LB+"Unwinding.replay",ns+"checkCut",ns+"verified",ns+"terminal"]
    return dict(zip(["law","cleanup","boundary","operation","witness"],[*names,ns+"answer"],strict=True))


def controls(slot):
    site,_ = mode(slot)
    names = {"proof:escaping-leaf":BR+"Controls.escaping",
             "proof:omitted-action":BR+"Controls.omitted" if site=="recover" else space(site)+"omitted"}
    if site=="stop":
        names["proof:forgotten-stop"] = BR+"Controls.missingStop"
    if site=="catch":
        names["proof:incorrect-catch"] = BR+"Controls.wrongCatch"
    return names


def prints(names):
    return "".join("#print axioms "+name+"\n" for name in names)


def recover(arm):
    head = code("BoundaryLink",(1,4))+"\n"+code("BoundaryRecovery",(10,14),(21,22))
    clean = code("BoundaryRecovery",(157,188))
    if arm!=DERIVED:
        queue = '[("",.loc younger),(dtor,.loc obj)]'
        run = """  refine Action.lift
    ((scalar (p := p) c n a b u id (.destroy dtor (.loc obj) :: .expire :: pend.code ctx.ret)
      (pend.values ctx.stack)).trans
      (proof c n a b (n+1) u (.expire :: pend.code ctx.ret) (pend.values ctx.stack))) ?_"""
        if arm==EXPLICIT:
            run = f"""  have chain : Drain p {queue} (localBefore c n a b u id)
      (destroyed c n a b (n+1) u) [event] :=
    .cons (scalar c n a b u id) (.cons (proof c n a b (n+1) u) .nil)
  refine Action.lift (chain.run (k := .expire :: pend.code ctx.ret) (vs := pend.values ctx.stack)) ?_"""
        clean = substitute(clean,("(schedule proof c n a b u id).jobs",queue),
                           (code("BoundaryRecovery",(177,179)),run+"\n"))
    head = substitute(head,("namespace BoundaryReplay.Recovery","namespace "+space("recover")[:-1]))
    # Close the scope of contextual parameters before inserting the open call.
    return (head+clean+"\nend "+space("recover")[:-1]+"\n\nnamespace "+space("recover")[:-1]+"\n"+
            code("BoundaryLink",(7,49))+"\nend "+space("recover")[:-1]+"\n")


def send(site,arm):
    """The target fixes the suspended stack. Only the third mode infers the leave count."""
    fn,flag,count = BOUNDARIES[site]
    ns = space(site)[:-1]
    text = f"""import BoundaryMode
import Theseus.Applications.Stop{fn.title()}

namespace {ns}
"""+code("BoundaryApplications",(8,22))+f"""
theorem checkCut : Check {fn} (initial {fn}) (send {flag}) := by
"""
    if arm==DERIVED:
        text += "  replay_boundary\n"
    else:
        text += code("BoundaryMode",(44,64))
        if arm==EXPLICIT:
            text += """    apply Process.leave
    case scan => cpp_ctor_eq
    case quiet => lifetime_eq
""" * count
            text += "    apply Process.done\n"
        else:
            # Populate a single existential Unwinding, no Process combinators.
            text += f"    apply Exists.intro (List.replicate {count} (.scope []))\n    apply Exists.intro\n    apply And.intro\n    ·\n"
            text += """      apply Unwinding.scope (w := []) (plan := .done)
      case scan => cpp_ctor_eq
      case exactQueue => lifetime_eq
""" * count
            text += "      exact Unwinding.stop\n"
        text += substitute(code("BoundaryMode",(72,83)),("cpp_boundary_handler)))","cpp_boundary_handler)"))
    outcome = ".stopped Boundary.reason" if site=="stop" else ".caught 38"
    indent = "  " if arm==DERIVED else "    "
    return text+indent+"""exact ⟨rfl,rfl,rfl,rfl,_,_,rfl⟩
"""+f"""
theorem verified : Boundary.Verified {fn} 38 ({outcome}) := checkCut.path

theorem terminal : To {fn} (initial {fn}) (.final (send {flag}).result.outcome) :=
  checkCut.complete

end {ns}
"""

# A plan node consumes exactly one entry. The final false guard still has to
# run. Ports and tickets are dependent indices, including all live memory.
PLAN = """
inductive Schedule (γ : GName) (p : Program) (o : Outside) :
    Port → Port → Assertion → Assertion → Word → Prop where
  | done {i j : Port} {P Q : Assertion} (guard : IndexedCut γ p o i j P Q []) :
      Schedule γ p o i j P Q []
  | next {i j k : Port} {P Q R : Assertion} {e : RollbackTrace.Event} {w : Word}
      (one : IndexedCut γ p o i j P Q [e]) (more : Schedule γ p o j k Q R w) :
      Schedule γ p o i k P R (e :: w)

theorem Schedule.replay {γ : GName} {p : Program} {o : Outside} {i j : Port}
    {P Q : Assertion} {w : Word} (h : Schedule γ p o i j P Q w) :
    IndexedCut γ p o i j P Q w := by
  induction h with
  | done guard => exact guard
  | next one _ ih => exact one.bind ih

"""


def growth(arm):
    ns = space("growth")[:-1]
    head = ("import InteractionClient\nimport InteractionCleanupRun\n\nnoncomputable section\nnamespace "+ns+"\n"+
            code("GrowthPrefix",(8,10)))
    release = substitute(code("InteractionCleanup",(35,48)),("theorem manual","theorem release"),
                         (": Retire p",": InteractionCleanup.Retire p"))
    if arm!=DIRECT:
        # Project the actual downstream consumer of the last-element cut.
        # A supplied wrapper, loop or old retire proof cannot stand in for it.
        prefix = substitute(code("GrowthPrefix",(66,126)),("theorem prefixRun","theorem buildPrefix"),
                        (":= prefixRun",":= buildPrefix"),("theorem call","theorem callClear"))
        if arm==DERIVED:
            head += PLAN
            prefix = substitute(prefix,("∀ γ, IndexedCut","∀ γ, Schedule"),("fun _ => ⟨(Clear.guard","fun _ => .done ⟨(Clear.guard"),
                                ("(cut γ).bind (rest γ)",".next (cut γ) (rest γ)"),
                                ("(cut 0).path","(cut 0).replay.path"))
        active = substitute(code("GrowthActive",(29,49),(72,97)),
                            ("theorem beforeFree","theorem emptyCut"),(":= call ",":= callClear "),
                            ("theorem suffix","theorem releaseBody"),(":= beforeFree ",":= emptyCut "))
        head += code("GrowthPrefix",(18,19))+"\n"+prefix+"\n"+active
        release = substitute(release,("Destruction.body","releaseBody"))
    else:
        head += "variable {p : Program}\n"
    return head+"\n"+release+f"""
theorem operation (link : Header.Linked library p) : InteractionCleanup.Operation p :=
  InteractionCleanup.run link (InteractionLoop.explicit link) (release link)

theorem spec : Grow.Spec program concrete concretePlan Tracked.Members :=
  InteractionCleanup.spec (operation linked)

theorem complete : Caller.Complete program 42 :=
  InteractionClient.complete @operation @release

theorem verified : Logic.VerifiedMain program (· = 42) (fun _ => False) :=
  complete.verified

end {ns}
"""


def positive(slot):
    site,arm = mode(slot)
    if site=="growth":
        result,extra = growth(arm),["spec","complete"]
    elif site=="recover":
        result,extra = recover(arm),["provider","main"]
    else:
        result,extra = send(site,arm),[]
    return result+"\n"+prints(positive_names(slot,extra))


def positive_names(slot,extra=None):
    site,_ = mode(slot)
    if extra is None:
        extra = {"growth":["spec","complete"],"recover":["provider","main"]}.get(site,[])
    return [*list(endpoints(slot).values())[:-1],*(space(site)+x for x in extra)]


def review_names(slot):
    return [endpoints(slot)["witness"],*controls(slot).values(),"Composition.ActiveCut.escaping"]


def review(slot):
    """Exact sets combine the projected safety proof with independent public witnesses."""
    site,_ = mode(slot)
    ns = space(site)[:-1]
    text = "import CleanupInput\nimport BoundaryControls\nimport ActiveCutControls\n"
    if site=="growth":
        text += "import InteractionLink\nimport Theseus.Library.Mini.Witness\n"
        text += f"""
namespace {ns}
open Theseus Library Library.Mini Mini.Grow Framework.LifetimeGrowth Logic Logic.Indexed
open Applications.Rebuild
variable {{p : Program}}

theorem answer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only,fun eq => eq.symm ▸ witness⟩

"""
        text += code("InteractionCleanupRun",(73,74)).replace("theorem reject","theorem omitted")
        text += """    (link : Header.Linked library p) (old : Ready m s q) (credits : PlanAt m q.plan b)
    (legal : b.Legal) (reserved : m.blocks[0]? = some none)
    (source : Grow.Input Tracked.Members m s q last) (pos : 0 < n) (bound : n ≤ limit)
    (cap : count q last ≤ n) (actual : gather order stack = ([.ptr s.loc,.num n,.ptr (Grow.arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31)
"""
        text += code("InteractionCleanupRun",(76,86))
        text += """  exact InteractionCleanup.reject
    (operation link (i:=i) old credits legal reserved source pos bound cap actual ordinary safe room)
    funded short
"""
    else:
        text += "\nnamespace "+ns+"\n"+code("BoundaryControls",(9,10))
        if site=="recover":
            text += substitute(code("BoundaryControls",(33,41)),
                               ("theorem recoveredExact","theorem answer"),("Recovery.observed","observed"))
        else:
            fn,flag,count = BOUNDARIES[site]
            text += code("BoundaryControls",(12,20))
            text += substitute(code("BoundaryControls",(21,22) if site=="stop" else (27,28)),
                               (fn+"Exact","answer"),(fn+"Check","checkCut"))
            text += f"""
theorem omitted {{bs : List Batch}} {{before : Memory}} {{t : State}}
    (short : bs.length < {count}) : ¬ Finish {fn} (send {flag}) before bs t := by
  intro h
  have size : bs.length = {count} := congrArg List.length h.1
  exact (Nat.ne_of_lt short) size
"""
    return text+"\nend "+ns+"\n\n"+prints(review_names(slot))


RESTORE = "Theseus.Applications.Restoration."
FORBID = ["Theseus.initial_sound","Theseus.RollbackTrace.record_sound",
          STOP+"strictReached",STOP+"permittedReached",RESTORE+"onThrow",RESTORE+"onReturn",
          MINI+"witness",BR+"Controls","Composition.ActiveCut"]


def evidence(slot):
    """Obligations include the linked application, not just a helper occurring in the file."""
    site,arm = mode(slot)
    ns = space(site)
    law,cleanup,boundary,operation,answer = endpoints(slot).values()
    banned,matching,local = list(FORBID),{},[]
    direct = {}
    if site=="recover":
        matching = {ns+x:RC+x for x in ("clean","operation","provider","linked","main","observed")}
        banned += [RC+x for x in ("clean","replay","fixture","operation","provider","linked","main","observed")]
        banned += [RESTORE+"Header.operation"]
        used = [law,cleanup,ns+"provider",ns+"operation",RESTORE+"Header.guardDispose",
                RESTORE+"Header.build","Theseus.Logic.Guard.consume_guard"]
        if arm==DERIVED:
            used += [RC+x for x in ("schedule","first","second")]+[LB+"Plan.replay"]
        else:
            banned += [RC+"schedule",LB+"Plan.replay"]
            if arm==EXPLICIT:
                used += ["Theseus.Framework.Drain.run"]
        # The scalar leaf itself uses Drain for its empty member list.
        # Check *direct* use at the two-object cut separately.
        for branch,term in [(DIRECT,"Theseus.Logic.Segment.trans"),
                            (EXPLICIT,"Theseus.Framework.Drain.run"),(DERIVED,LB+"Plan.replay")]:
            direct[term] = arm==branch
        roots = {operation:used, boundary:[operation,RESTORE+"checked"],ns+"main":[operation]}
        witnesses = [boundary,RESTORE+"onThrow",RESTORE+"onReturn"]
    elif site=="growth":
        matching = {cleanup:IC+"manual",operation:IC+"direct",ns+"spec":IC+"directSpec",
                    boundary:GR+"InteractionLink.directVerified"}
        banned += [IC+x for x in ("manual","composed","direct","composedCleanup","both","inferredLoop")]
        banned += [GR+x for x in ("execute","install","retire","suffix","beforeFree","prefixRun","call",
                                 "InteractionLink","InteractionLoop.inferred")]
        banned += [MINI+"implementation",MINI+"destructor","Theseus.Applications.Rebuild.attempt"]
        used = [law,cleanup,GR+"InteractionLoop.explicit",IC+"run",IC+"unwind",IC+"fill",
                IC+"refuseLast",IC+"recover","Theseus.Framework.Retirement.raised"]
        if arm==DIRECT:
            used += [MINI+"Destruction.body"]
            banned += [GR+"retirement"]
        else:
            local += [MINI+"Destruction.body"]
            used += [ns+n for n in ("buildPrefix","callClear","emptyCut","releaseBody")]
            used += [GR+"retirement",GR+"AtFree.releaseTable","Theseus.Framework.LifetimeGrowth.IndexedCut.bind"]
            if arm==DERIVED:
                used += [ns+"Schedule.replay"]
        roots = {operation:used,ns+"spec":[operation,IC+"spec"],
                 boundary:[operation,cleanup,ns+"complete",GR+"InteractionClient.install",
                           GR+"InteractionClient.complete",GR+"runClient"]}
        witnesses = [boundary,MINI+"witness"]
    else:
        fn = BOUNDARIES[site][0]
        matching = {cleanup:BR+fn+"Check",boundary:BR+fn+"Verified"}
        banned += [BR+fn+"Check",BR+fn+"Verified"]
        used = [law,cleanup,STOP+fn,LB+"Check.raise",LB+"Check.path"]
        if arm==DIRECT:
            banned += [LB+"Process.leave",LB+"Process.done"]
        else:
            used += [LB+"Process.leave",LB+"Process.done"]
        if site=="catch":
            used += ["Theseus.Framework.Boundary.Returned.done"]
        roots = {boundary:used,operation:[cleanup,LB+"Check.complete"]}
        witnesses = [cleanup,STOP+fn+"Reached"]
    return dict(cuts=matching,roots=roots,blocked=banned,local=local,direct=direct,witness={answer:witnesses})


def names(xs,quote="``"):
    return "["+",".join(quote+x for x in xs)+"]"


def markers(slot):
    return ["same "+a+" "+b for a,b in evidence(slot)["cuts"].items()]+["checked cleanup "+" ".join(mode(slot))]


def audit(slot):
    e = evidence(slot)
    checks = "".join(
        f"""  unless ← Meta.isDefEq (← getConstInfo ``{a}).type (← getConstInfo ``{b}).type do
    throwError "changed type of {a}"
  logInfo "same {a} {b}"
""" for a,b in e["cuts"].items())
    clean = endpoints(slot)["cleanup"]
    if e["direct"]:
        checks += f"""  let .thmInfo th ← getConstInfo ``{clean} | throwError "expected cleanup theorem"
  let deps := th.value.getUsedConstants
"""
        for term,wanted in e["direct"].items():
            checks += f'  unless (deps.contains ``{term}) == {str(wanted).lower()} do throwError "wrong use of {term}"\n'
    closure = "".join(f"  checkPass env {names([root])} blocked {names(needs)}\n"
                      for root,needs in e["roots"].items())
    witness = "".join(f"  checkPass env {names([root])} [] {names(needs)}\n"
                      for root,needs in e["witness"].items())
    if e["local"]:
        closure += f"  checkPass env {names([clean])} {names(e['local'])} []\n"
    if slot["case"]=="growth":
        witness += "  checkPass env [``GrowthReplay.LocalCleanup.omitted] blocked [``GrowthReplay.LocalCleanup.operation,``GrowthReplay.InteractionCleanup.reject]\n"
    return f"""import CleanupReject
import tests.framework.AuditModules

open Lean Theseus.Tests
set_option maxHeartbeats 24000000

run_meta do
{checks}
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := {names(e["blocked"],"`")}
{closure}  checkModules env [`CleanupInput] blocked {names(positive_names(slot))}
{witness}  checkModules env [`CleanupReject] [] [``{endpoints(slot)["witness"]}]
  checkPass env {names(review_names(slot))} [] []
  logInfo "{markers(slot)[-1]}"
"""


def checked_sources(case):
    files = set()
    for m,srcs in NATIVE.items():
        if m not in case["graph"]:
            continue
        src = ROOT/case["graph"][m]["path"]
        observed = [x for x in src.read_text().splitlines() if x.startswith("-- ") and
                    " SHA256 " in x and not x.startswith("-- Declarations ")]
        paths = ["Source"] if (m.startswith("Theseus.Applications.Stop") or
                               m=="Theseus.Library.Recovery.Body") else srcs
        same(observed,["-- "+k+" SHA256 "+digest(ROOT/s) for k,s in zip(paths,srcs,strict=True)],
             "native source "+m)
        files.update(srcs)
    return files


def read_prints(log,expected):
    reports = []
    for line in log.splitlines():
        hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        need(hit is not None,"unexpected cleanup report")
        axs = hit[2].split(", ") if hit[2] else []
        need(set(axs)<={"propext","Quot.sound","Classical.choice"} and len(axs)==len(set(axs)),"assumptions")
        reports.append([hit[1],axs])
    same([r[0] for r in reports],expected,"ordered cleanup reports")
    return reports


WITNESS = {"Theseus.Applications.StopWitness","Theseus.Applications.RecoverWitness",MINI+"Witness"}


class Cleanup(p.Adapter):
    ROW = "cleanup"
    POLICY = "ed0a4f6405f1b864ae810ae856373c4b48d4ff451494630c1a3e4f85702b9c98"
    SELF, SITES, ARMS, MEASURED, AUDIT = SELF, SITES, ARMS, MEASURED, AUDIT
    endpoints = staticmethod(endpoints)
    controls = staticmethod(controls)

    def support(self):
        for path,pin in PINS.items():
            same(digest(ROOT/path),pin,"reviewed lifetime source "+path)
        graph,native = p.support("boundaries","growth-combinations","active-cut")
        # Never stage witness objects beside the input. Compile them downstream.
        for m in WITNESS:
            graph[m] = dict(graph[m],compile=True)
        return graph,native

    def design(self,folder,slot,deps):
        texts = {MEASURED:positive(slot),CONTROL:review(slot),AUDIT:audit(slot)}
        case = p.graph(folder,texts,deps,AUDIT)
        active = p.links.restrict(MEASURED,case["graph"],case["native"])
        same(active["order"],case["order"][:len(active["order"])],"control preloading")
        same(case["native"],{},"pretranslated units")
        forbidden = WITNESS | {"BoundaryApplications","BoundaryLink","BoundaryControls","ActiveCutControls",
                               "InteractionAudit","InteractionLink",CONTROL,AUDIT}
        need(forbidden.isdisjoint(active["graph"]),"witness, old client or control visible to input")
        site = slot["case"]
        expect = {"recover":{"Theseus.Library.Guard.Library","Theseus.Library.Guard.Recovered"},
                  "growth":{MINI+"Library",MINI+"Program"}}
        for s,(fn,_,_) in BOUNDARIES.items():
            expect[s] = {"Theseus.Applications.Stop"+fn.title()}
        same(sorted(set(NATIVE)&active["graph"].keys()),sorted(expect[site]),"source identity")
        required = WITNESS-{MINI+"Witness"} if site!="growth" else WITNESS
        need(required<=set(case["order"]),"missing witness replay")
        return texts,case

    def inputs(self,case,slot,texts):
        return set(PINS)|checked_sources(case)

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"module inventory")
        return self.projected(slot,{m:logs[m] for m in texts})

    def projected(self,slot,logs):
        """Check just the projection reports. Full approval also needs the inventory above."""
        same(list(logs), [MEASURED,CONTROL,AUDIT], "projected modules")
        same(logs[AUDIT].splitlines(),markers(slot),"type and dependency audit")
        ready = read_prints(logs[MEASURED],positive_names(slot))
        rest = read_prints(logs[CONTROL],review_names(slot))
        return dict(universal=ready,controlAndWitness=rest,audit=markers(slot),required=evidence(slot))

    def prices(self,case,slot,texts,raw):
        bill = p.partition(case,texts,MEASURED,raw,PINS,checked_sources(case))
        # References classify the source scopes. Some commands serve several
        # purposes, so these lists are not four additional additive prices.
        site,arm = mode(slot)
        details = {
            "leaf-proofs": {"recover":["BoundaryRecovery","Theseus.Applications.RecoverLifecycle"],
                            "growth":["GrowthPrefix","Theseus.Library.Mini.Destruction"],
                            "stop":["BoundaryMode"],"catch":["BoundaryMode"]}[site],
            "cut-laws": ["Theseus.Framework.LifetimeGrowth" if site=="growth" else
                         "Theseus.Framework.LifetimeBoundary"],
            "finite-plan":[MEASURED] + (["BoundaryRecovery"] if site=="recover" and arm==DERIVED else []),
            "release-lemmas": {"recover":["Theseus.Logic.GuardIris"],
                               "growth":["GrowthActive"],"stop":["BoundaryMode"],"catch":["BoundaryMode"]}[site]}
        need(all(m in case["graph"] for group in details.values() for m in group),"charge scope")
        bill["evidence"] = details
        return bill


runner = Cleanup()
project, sources = runner.project, runner.sources
bind, approved = runner.bind, runner.approved
produce, check = runner.produce, runner.check
